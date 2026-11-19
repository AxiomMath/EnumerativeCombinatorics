/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib

/-! # The formal challenge: Chapters 1-7 of Stanley, *Enumerative Combinatorics*

The main results of Sections 1.1-1.10, 2.1-2.7, 3.1-3.21 and 4.1-4.7 of R. P. Stanley,
*Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012, and of
Sections 5.1-5.6, 6.1-6.7 and 7.1-7.24 and Appendices 1 and 2 to Chapter 7 of Vol. 2, Cambridge
University Press, 1999, stated over Mathlib.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### Generating functions and words (Sections 1.1-1.2) -/

section GeneratingFunctions

open Finset

/-- The exponential generating function `∑ a n * x ^ n / n!` of a sequence `a`. -/
noncomputable def egf {R : Type*} [Ring R] [Algebra ℚ R] (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => algebraMap ℚ R (1 / n.factorial) * a n

/-- Words with prescribed letter counts: the permutations `S_M` of the multiset
`M = {a ^ (m a)}`, as words of length `∑ a, m a` in which each letter `a` occurs `m a` times. -/
def wordsOf {α : Type*} [DecidableEq α] [Fintype α] (m : α → ℕ) : Finset (Fin (∑ a, m a) → α) :=
  Finset.univ.filter fun w => ∀ a, (Finset.univ.filter fun i => w i = a).card = m a

end GeneratingFunctions

/-! ### Lattice paths (Section 1.2) -/

section LatticePaths

open Finset

/-- A lattice path of length `k` in `ℤ ^ d` with steps in `S`: a sequence `v₀, …, v_k` whose
consecutive differences `v i - v (i - 1)` lie in `S`. It goes from `v 0` to `v k`. -/
def IsLatticePath {d k : ℕ} (S : Set (Fin d → ℤ)) (v : Fin (k + 1) → Fin d → ℤ) : Prop :=
  ∀ i : Fin k, v i.succ - v i.castSucc ∈ S

end LatticePaths

/-! ### Statistics of words and permutations (Sections 1.3-1.4) -/

section PermutationStatistics

open Finset Polynomial

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The descent set `D(w)` of a word: the 1-based positions `i` with `w i > w (i + 1)`. -/
def descentSet (w : Fin n → α) : Finset ℕ :=
  (univ.filter fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ w j < w i).image fun i => i.val + 1

/-- The number of descents `des(w)` of a word. -/
def des (w : Fin n → α) : ℕ := (descentSet w).card

/-- The major index `maj(w)` of a word: the sum of its descent positions. -/
def maj (w : Fin n → α) : ℕ := ∑ i ∈ descentSet w, i

/-- The number of inversions `inv(w)` of a word: pairs of positions `i < j` with `w j < w i`. -/
def numInversions (w : Fin n → α) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- The left-to-right maxima of a word: the positions whose letter exceeds every earlier one. -/
def ltrMaxima (w : Fin n → α) : Finset (Fin n) := univ.filter fun i => ∀ j, j < i → w j < w i

/-- A word is alternating if `w₁ > w₂ < w₃ > ⋯`. -/
def IsAlternating (w : Fin n → α) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (Even i.val ↔ w j < w i)

instance (w : Fin n → α) : Decidable (IsAlternating w) := by
  unfold IsAlternating; infer_instance

/-- The Euler number `E_n`: the number of alternating permutations of `[n]`. -/
def eulerNumber (n : ℕ) : ℕ := (univ.filter fun w : Equiv.Perm (Fin n) => IsAlternating ⇑w).card

/-- `α_n(S)`: the number of permutations of `[n]` whose descent set is contained in `S`. -/
def alphaDes (n : ℕ) (S : Finset ℕ) : ℕ :=
  (univ.filter fun w : Equiv.Perm (Fin n) => descentSet ⇑w ⊆ S).card

/-- `β_n(S)`: the number of permutations of `[n]` whose descent set is `S`. -/
def betaDes (n : ℕ) (S : Finset ℕ) : ℕ :=
  (univ.filter fun w : Equiv.Perm (Fin n) => descentSet ⇑w = S).card

/-- The Eulerian polynomial `A_d(x) = ∑_{w ∈ S_d} x ^ (1 + des w)`, with `A_0(x) = 1` as the
book sets it. -/
noncomputable def eulerianPoly : ℕ → Polynomial ℕ
  | 0 => 1
  | d + 1 => ∑ w : Equiv.Perm (Fin (d + 1)), X ^ (1 + des ⇑w)

/-- The Eulerian number `A(d, k)`: the coefficient of `x ^ k` in `A_d(x)`. -/
noncomputable def eulerian (d k : ℕ) : ℕ := (eulerianPoly d).coeff k

/-- The number of cycles `c(w)` of a permutation, fixed points included. -/
def numCycles {β : Type*} [Fintype β] [DecidableEq β] (w : Equiv.Perm β) : ℕ :=
  w.partition.parts.card

/-- The signed Stirling number of the first kind `s(n, k) = (-1) ^ (n - k) c(n, k)`. -/
def stirlingFirstSigned (n k : ℕ) : ℤ := (-1) ^ (n - k) * (Nat.stirlingFirst n k : ℤ)

/-- The q-integer `(n) = 1 + q + ⋯ + q ^ (n - 1)`. -/
noncomputable def qNat (R : Type*) [Semiring R] (n : ℕ) : Polynomial R := ∑ i ∈ range n, X ^ i

/-- The q-factorial `(n)! = (1)(2)⋯(n)`. -/
noncomputable def qFactorial (R : Type*) [CommSemiring R] (n : ℕ) : Polynomial R :=
  ∏ i ∈ range n, qNat R (i + 1)

end PermutationStatistics

/-! ### The standard form and the cycle indicator (Section 1.3) -/

section Cycles

open Finset

variable {n : ℕ}

/-- The standard form of a permutation `w` of `[n]`: its cycles, each written
`(m, w m, w² m, …)` starting from its largest element `m`, listed in increasing order of their
largest elements. Fixed points are cycles of length one. -/
def standardForm (w : Equiv.Perm (Fin n)) : List (List (Fin n)) :=
  ((List.finRange n).filter fun m => decide (∀ y, w.SameCycle m y → y ≤ m)).map fun m =>
    (List.range (univ.filter fun y => w.SameCycle m y).card).map fun k => (w ^ k) m

/-- The word `ŵ` of a permutation `w`: its standard form with the parentheses erased. -/
def fundamentalWord (w : Equiv.Perm (Fin n)) : Fin n → Fin n :=
  fun i => (standardForm w).flatten.getD i.val i

/-- `c_i(w)`: the number of cycles of length `i` of a permutation `w`, fixed points counting as
cycles of length one. The type of `w` is `(c_1(w), …, c_n(w))`. -/
def cycleTypeCount {β : Type*} [Fintype β] [DecidableEq β] (w : Equiv.Perm β) (i : ℕ) : ℕ :=
  w.partition.parts.count i

/-- The cycle indicator `Z_n = (1/n!) ∑_{w ∈ S_n} t_1^{c_1(w)} ⋯ t_n^{c_n(w)}`, with the variable
`t_i` being `MvPolynomial.X i`. For `n = 0` it is `1`. -/
noncomputable def cycleIndicator (n : ℕ) : MvPolynomial ℕ ℚ :=
  MvPolynomial.C (1 / (n.factorial : ℚ)) *
    ∑ w : Equiv.Perm (Fin n), ∏ i ∈ Icc 1 n, MvPolynomial.X i ^ cycleTypeCount w i

end Cycles

/-! ### Inversion tables (Section 1.3) -/

section Inversions

open Finset Polynomial

variable {n : ℕ}

/-- The inversion table `I(w)` of a permutation: its entry at the letter `i` is the number of
letters `j > i` that appear to the left of `i` in the word of `w`. -/
def inversionTable (w : Equiv.Perm (Fin n)) : Fin n → ℕ :=
  fun i => (univ.filter fun j : Fin n => i < j ∧ w.symm j < w.symm i).card

/-- The set `T_n` of inversion tables: sequences `(a_1, …, a_n)` with `0 ≤ a_i ≤ n - i`
(0-indexed: `a i ≤ n - 1 - i`). -/
def inversionTables (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n => range (n - i)

end Inversions

/-! ### Excedances (Section 1.4) -/

section Excedances

open Finset

variable {n : ℕ}

/-- The excedances of a permutation `w` of `[n]`: the `i` with `w(i) > i`. -/
def excedances (w : Equiv.Perm (Fin n)) : Finset (Fin n) := univ.filter fun i => i < w i

/-- The weak excedances of a permutation `w` of `[n]`: the `i` with `w(i) ≥ i`. -/
def weakExcedances (w : Equiv.Perm (Fin n)) : Finset (Fin n) := univ.filter fun i => i ≤ w i

end Excedances

/-! ### Compatible functions (Section 1.4) -/

section Compatible

open Finset

variable {n : ℕ}

/-- Definition 1.4.10: `f` is `w`-compatible if `f(w_1) ≥ f(w_2) ≥ ⋯ ≥ f(w_n)`, with
`f(w_i) > f(w_{i+1})` whenever `w_i > w_{i+1}`. -/
def IsCompatible {β : Type*} [LinearOrder β] (w : Equiv.Perm (Fin n)) (f : Fin n → β) : Prop :=
  (∀ i j : Fin n, j.val = i.val + 1 → f (w j) ≤ f (w i)) ∧
    ∀ i j : Fin n, j.val = i.val + 1 → w j < w i → f (w j) < f (w i)

instance {β : Type*} [LinearOrder β] (w : Equiv.Perm (Fin n)) (f : Fin n → β) :
    Decidable (IsCompatible w f) := by
  unfold IsCompatible; infer_instance

/-- `A(w)`: the `w`-compatible functions `[n] → ℕ`. -/
def compatibleSet (w : Equiv.Perm (Fin n)) : Set (Fin n → ℕ) := {f | IsCompatible w f}

/-- `A_m(w) = A(w) ∩ [m]^[n]`: the `w`-compatible functions `[n] → [m]`. -/
def compatibleSetBounded (m : ℕ) (w : Equiv.Perm (Fin n)) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Icc 1 m).filter (IsCompatible w)

end Compatible

/-! ### The Foata map and the inverse descent set (Section 1.4) -/

section Foata

open Finset Polynomial
open scoped List

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- One step `γ_k ↦ γ_{k+1}` of the Foata map: if the last letter of `γ` is greater (respectively
smaller) than `a`, split `γ` after each letter greater (respectively smaller) than `a`, shift each
compartment cyclically one unit to the right, and place `a` at the end. -/
def foataStep (γ : List α) (a : α) : List α :=
  let p : α → Bool := fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)
  ((γ.splitBy fun x _ => !p x).map fun c => c.rotate (c.length - 1)).flatten ++ [a]

/-- The Foata map on lists: `γ_n`, obtained from the empty list by one `foataStep` per letter. -/
def foataList (l : List α) : List α := l.foldl foataStep []

/-- The Foata map `ϕ` on words `w : Fin n → α` (for a permutation `w`, applied to `⇑w`). The
default letter `w i` is never used, since `foataList` preserves length. -/
def foataWord (w : Fin n → α) : Fin n → α :=
  fun i => (foataList (List.ofFn w)).getD i (w i)

/-- Equation (1.44): two statistics `f, g` on a finite set have a symmetric joint distribution if
`#{x : f x = j, g x = k} = #{x : f x = k, g x = j}` for all `j, k`. -/
def HasSymmJointDistrib {S : Type*} [Fintype S] (f g : S → ℕ) : Prop :=
  ∀ j k : ℕ, #{x | f x = j ∧ g x = k} = #{x | f x = k ∧ g x = j}

/-- The inverse descent set `ID(w) = D(w⁻¹)` of a permutation. -/
def invDescentSet (w : Equiv.Perm (Fin n)) : Finset ℕ := descentSet ⇑w⁻¹

/-- The inverse major index `imaj(w) = maj(w⁻¹)` of a permutation. -/
def imaj (w : Equiv.Perm (Fin n)) : ℕ := maj ⇑w⁻¹

end Foata

/-! ### Pattern avoidance (Section 1.5) -/

section PatternAvoidance

open Finset

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A word `w` is `u`-avoiding, for a pattern `u ∈ S_k`, if no subsequence of `w` of length `k`
has its terms in the same relative order as `u`. -/
def Avoids (w : Fin n → α) {k : ℕ} (u : Equiv.Perm (Fin k)) : Prop :=
  ¬ ∃ f : Fin k → Fin n, (∀ a b, a < b → f a < f b) ∧ ∀ a b, (w (f a) < w (f b) ↔ u a < u b)

instance (w : Fin n → α) {k : ℕ} (u : Equiv.Perm (Fin k)) : Decidable (Avoids w u) := by
  unfold Avoids; infer_instance

/-- The sequences `λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ ≥ 0` with `λᵢ ≤ n - i` (the book's `1`-based `i`; here
`l i < n - i` for `i : Fin n`). -/
def staircaseSeqs (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n => range (n - i.val)).filter fun l => ∀ i j, i ≤ j → l j ≤ l i

end PatternAvoidance

/-! ### Binary trees and increasing trees (Section 1.5) -/

section IncreasingTrees

open Finset

variable {n : ℕ}

/-- The symmetric-order reading of a labelled binary tree: left subtree, root, right subtree. -/
def symmOrder {β : Type*} : BinaryTree β → List β
  | .nil => []
  | .node a l r => symmOrder l ++ a :: symmOrder r

/-- Every label of a binary tree is smaller than the labels below it. -/
def IsIncreasing : BinaryTree ℕ → Prop
  | .nil => True
  | .node a l r =>
    (∀ b ∈ symmOrder l, a < b) ∧ (∀ b ∈ symmOrder r, a < b) ∧ IsIncreasing l ∧ IsIncreasing r

/-- An increasing binary tree on `[n]`: its vertices are labelled `1, …, n`, each once, and the
labels increase along every path from the root. -/
def IsIncreasingBinaryTree (n : ℕ) (t : BinaryTree ℕ) : Prop :=
  (symmOrder t).Perm (List.range' 1 n) ∧ IsIncreasing t

/-- The number of vertices of a binary tree having a left successor. -/
def numWithLeft {β : Type*} : BinaryTree β → ℕ
  | .nil => 0
  | .node _ l r => (match l with | .nil => 0 | .node .. => 1) + numWithLeft l + numWithLeft r

/-- A binary tree is complete if every vertex has either no successor or two. -/
def IsComplete {β : Type*} : BinaryTree β → Prop
  | .nil => True
  | .node _ l r => (l.numNodes = 0 ↔ r.numNodes = 0) ∧ IsComplete l ∧ IsComplete r

/-- The unordered increasing trees on `{0, 1, …, n}` with root `0`, as parent functions:
`p i ≤ i` is the parent of the vertex `i + 1`. The successors of `v` are the `i + 1` with
`p i = v`, and an endpoint is a vertex of `[n]` with no successor. -/
def increasingTrees (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n => range (i.val + 1)

end IncreasingTrees

/-! ### The secant and tangent series (Section 1.6) -/

section SecTan

open Finset PowerSeries

/-- The formal power series `sec x = 1 / cos x` over `ℚ`. -/
noncomputable def secSeries : PowerSeries ℚ := (cos ℚ)⁻¹

/-- The formal power series `tan x = sin x · sec x` over `ℚ`. -/
noncomputable def tanSeries : PowerSeries ℚ := sin ℚ * secSeries

end SecTan

/-! ### Flip equivalence of binary trees (Section 1.6) -/

section FlipEquivalence

open Finset

/-- The flip of a labelled binary tree at the vertex labelled `a`: its left and right subtrees are
interchanged. -/
def flipAt (a : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node b l r => if b = a then .node b r l else .node b (flipAt a l) (flipAt a r)

/-- The flip-equivalence classes of increasing binary trees on `[n]`: two trees are equivalent when
a sequence of flips takes one to the other. -/
def FlipClasses (n : ℕ) : Type :=
  Quot fun s t : {t : BinaryTree ℕ // IsIncreasingBinaryTree n t} => ∃ a, t.1 = flipAt a s.1

end FlipEquivalence

/-! ### The ab-index and the cd-index (Section 1.6) -/

section CDIndex

open Finset

variable {n : ℕ}

/-- The letters `a`, `b` of the `ab`-index. -/
inductive ABLetter
  | a
  | b
  deriving DecidableEq

/-- The letters `c`, `d` of the `cd`-index. -/
inductive CDLetter
  | c
  | d
  deriving DecidableEq

/-- The characteristic monomial (1.60) `u_S = e₁ e₂ ⋯ e_{n-1}` of `S ⊆ [n - 1]`, with `e_i = b`
if `i ∈ S` and `e_i = a` otherwise. -/
noncomputable def charMonomial (n : ℕ) (S : Finset ℕ) : FreeAlgebra ℤ ABLetter :=
  ((List.range' 1 (n - 1)).map fun i =>
    FreeAlgebra.ι ℤ (if i ∈ S then ABLetter.b else ABLetter.a)).prod

/-- The substitution `c ↦ a + b`, `d ↦ ab + ba`: `Φ ↦ Φ(a + b, ab + ba)`. -/
noncomputable def cdSubst : FreeAlgebra ℤ CDLetter →ₐ[ℤ] FreeAlgebra ℤ ABLetter :=
  FreeAlgebra.lift ℤ fun x => match x with
    | .c => FreeAlgebra.ι ℤ ABLetter.a + FreeAlgebra.ι ℤ ABLetter.b
    | .d => FreeAlgebra.ι ℤ ABLetter.a * FreeAlgebra.ι ℤ ABLetter.b +
        FreeAlgebra.ι ℤ ABLetter.b * FreeAlgebra.ι ℤ ABLetter.a

/-- The `ab`-index (1.63) `Ψ_n = ∑_{w ∈ S_n} u_{D(w)}` of the symmetric group. -/
noncomputable def abIndex (n : ℕ) : FreeAlgebra ℤ ABLetter :=
  ∑ w : Equiv.Perm (Fin n), charMonomial n (descentSet ⇑w)

/-- `ω(S) ⊆ [n - 2]`: the `i` such that exactly one of `i`, `i + 1` lies in `S`. -/
def omega (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Icc 1 (n - 2)).filter fun i => (i ∈ S ↔ i + 1 ∉ S)

end CDIndex

/-! ### q-binomial coefficients and partition counts (Section 1.7) -/

section QBinomial

open Finset Polynomial

/-- The q-binomial coefficient `(n k)`, defined by the q-Pascal recurrence (1.67). -/
noncomputable def qBinom (R : Type*) [Semiring R] : ℕ → ℕ → Polynomial R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom R n (k + 1) + X ^ (n - k) * qBinom R n k

/-- `p_k(n)`: the number of partitions of `n` into exactly `k` parts. -/
def numPartitionsParts (n k : ℕ) : ℕ :=
  (univ.filter fun l : Nat.Partition n => l.parts.card = k).card

/-- `p(j, k, n)`: the number of partitions of `n` into at most `k` parts, each at most `j`. -/
def numPartitionsBox (j k n : ℕ) : ℕ :=
  (univ.filter fun l : Nat.Partition n => l.parts.card ≤ k ∧ ∀ i ∈ l.parts, i ≤ j).card

end QBinomial

/-! ### Parts and conjugates of partitions (Sections 1.7-1.8) -/

section Partitions

open Finset Polynomial

/-- `λ_{i+1}`: the `(i+1)`-st largest part of the partition `l` (`0` if `l` has at most `i` parts),
so that `l` is the weakly decreasing sequence `(partitionPart l 0, partitionPart l 1, ...)`. -/
def partitionPart {n : ℕ} (l : Nat.Partition n) (i : ℕ) : ℕ :=
  (l.parts.sort (· ≥ ·)).getD i 0

/-- `∑_{j<N} #{s_i > j} = ∑_i min(s_i, N)`. -/
theorem sum_range_card_filter_lt (N : ℕ) (s : Multiset ℕ) :
    ∑ j ∈ range N, (s.filter (j < ·)).card = (s.map (min · N)).sum :=
  sorry

/-- The parts of the conjugate partition sum to `n`. -/
theorem sum_range_card_filter_parts {n : ℕ} (l : Nat.Partition n) :
    ((Multiset.range n).map fun j => (l.parts.filter (j < ·)).card).sum = n :=
  sorry

/-- The conjugate partition `λ'`, whose `j`-th part is `λ'_j = #{i : λ_i ≥ j}`: its Young diagram
is the reflection of that of `λ` in the main diagonal. -/
def partitionConjugate {n : ℕ} (l : Nat.Partition n) : Nat.Partition n :=
  Nat.Partition.ofSums n ((Multiset.range n).map fun j => (l.parts.filter (j < ·)).card)
    (sum_range_card_filter_parts l)

end Partitions

/-! ### q-multinomial coefficients (Section 1.7) -/

section QMultinomial

open Finset Polynomial

variable (R : Type*) [CommSemiring R]

/-- The q-multinomial coefficient `(n; a_1, ..., a_m)` with `n = a_1 + ⋯ + a_m`, defined by the
product formula (1.66): `(n; a_1, ..., a_m) = (n a_1) (n - a_1; a_2, ..., a_m)`. -/
noncomputable def qMultinomial : {m : ℕ} → (Fin m → ℕ) → R[X]
  | 0, _ => 1
  | _ + 1, a => qBinom R (∑ i, a i) (a 0) * qMultinomial (Fin.tail a)

end QMultinomial

/-! ### The equivalences of the Twelvefold Way (Section 1.9) -/

section TwelvefoldWay

open Finset

variable {N X : Type*}

/-- `f` and `g` are equivalent with `N` indistinguishable: `f (u a) = g a` for a bijection
`u : N → N`. -/
def BallsEquiv (f g : N → X) : Prop :=
  ∃ u : Equiv.Perm N, ∀ a, f (u a) = g a

/-- `f` and `g` are equivalent with `X` indistinguishable: `v (f a) = g a` for a bijection
`v : X → X`. -/
def BoxesEquiv (f g : N → X) : Prop :=
  ∃ v : Equiv.Perm X, ∀ a, v (f a) = g a

/-- `f` and `g` are equivalent with `N` and `X` indistinguishable: `v (f (u a)) = g a` for
bijections `u : N → N` and `v : X → X`. -/
def BothEquiv (f g : N → X) : Prop :=
  ∃ u : Equiv.Perm N, ∃ v : Equiv.Perm X, ∀ a, v (f (u a)) = g a

end TwelvefoldWay

/-! ### Complete flags (Section 1.10) -/

section Flags

open Finset

variable (F : Type*) [Field F] [Fintype F] {n : ℕ}

/-- `F(n, q)`: the complete flags `{0} = V_0 ⊂ V_1 ⊂ ⋯ ⊂ V_n = F_q^n` with `dim V_i = i`. -/
def CompleteFlag (n : ℕ) : Type _ :=
  {V : Fin (n + 1) → Submodule F (Fin n → F) // Monotone V ∧ ∀ i, Module.finrank F (V i) = i}

end Flags

/-! ### Monic irreducible polynomials and partitions (Section 1.10) -/

section MonicIrreducible

open Finset Polynomial

/-- `I(K)`: the nonconstant monic irreducible polynomials over the field `K`. -/
abbrev MonicIrreducible (K : Type*) [Field K] : Type _ := {f : K[X] // f.Monic ∧ Irreducible f}

/-- `Par`: the set of all partitions of all nonnegative integers; `λ = ⟨|λ|, λ⟩`. -/
abbrev Par : Type := Σ n : ℕ, n.Partition

end MonicIrreducible

/-! ### Orbit types (Section 1.10) -/

section OrbitType

open Finset Polynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- The orbit type `Φ_M : I(K) → Par` of `M ∈ Mat(n, K)`: `Φ_M(f)` has
`((r_{i-1} - r_i) - (r_i - r_{i+1})) / deg f` parts equal to `i`, where `r_i` is the rank of
`f(M)^i`. -/
noncomputable def orbitType (M : Matrix (Fin n) (Fin n) K) (f : MonicIrreducible K) : Par :=
  let r : ℕ → ℕ := fun i => ((aeval M (f : K[X])) ^ i).rank
  let d := (f : K[X]).natDegree
  ⟨_, Nat.Partition.ofMultiset
    (∑ i ∈ Icc 1 n, Multiset.replicate (((r (i - 1) - r i) - (r i - r (i + 1))) / d) i)⟩

end OrbitType

/-! ### Conjugacy classes of matrices (Section 1.10) -/

section ConjClasses

open Finset Polynomial

variable (F : Type*) [Field F] [Fintype F]

/-- `ω(n, q)`: the number of orbits of the adjoint action of `GL(n, q)` on `Mat(n, q)`,
i.e. of conjugacy classes of the monoid `Mat(n, q)` (whose units are `GL(n, q)`). -/
noncomputable def numConjClasses (n : ℕ) : ℕ :=
  Nat.card (ConjClasses (Matrix (Fin n) (Fin n) F))

end ConjClasses

/-! ### The cycle indicator of matrices (Section 1.10) -/

section CycleIndicator

open Finset Polynomial

variable (F : Type*) [Field F] [Fintype F]

/-- The indeterminate `t_{f,λ}` of the cycle indicator, with the convention `t_{f,∅} = 1`. -/
noncomputable def cycleVar (f : MonicIrreducible F) (l : Par) :
    MvPolynomial (MonicIrreducible F × Par) ℚ :=
  if l.1 = 0 then 1 else MvPolynomial.X (f, l)

/-- The monomial `t^{Φ_M} = ∏_{f ∈ I} t_{f, Φ_M(f)}` of a matrix `M`. -/
noncomputable def cycleMonomial {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    MvPolynomial (MonicIrreducible F × Par) ℚ :=
  ∏ᶠ f : MonicIrreducible F, cycleVar F f (orbitType M f)

/-- The cycle indicator `Z_n(t; q) = (1/γ(n)) ∑_{M ∈ Mat(n, q)} t^{Φ_M}`. -/
noncomputable def matrixCycleIndicator (n : ℕ) : MvPolynomial (MonicIrreducible F × Par) ℚ :=
  (1 / (Nat.card (GL (Fin n) F) : ℚ)) • ∑ M : Matrix (Fin n) (Fin n) F, cycleMonomial F M

/-- `c_f(λ)`: the number of automorphisms of the `F_q[u]`-module
`⨁_i F_q[u]/(f(u)^{λ_i})`, i.e. of matrices commuting with a fixed matrix of orbit type
`f ↦ λ`, `g ↦ ∅` (`g ≠ f`). -/
noncomputable def centralizerCount (f : MonicIrreducible F) (l : Par) : ℕ :=
  Nat.card ((Π i : Fin l.2.parts.toList.length,
      F[X] ⧸ Ideal.span {(f : F[X]) ^ l.2.parts.toList.get i}) ≃ₗ[F[X]]
    (Π i : Fin l.2.parts.toList.length,
      F[X] ⧸ Ideal.span {(f : F[X]) ^ l.2.parts.toList.get i}))

/-- `M` is diagonalizable over `K`: it is conjugate under `GL(n, K)` to a diagonal matrix. -/
def IsDiagonalizable {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ d : Fin n → K, IsConj M (Matrix.diagonal d)

/-- `h_i = λ'_1 + ⋯ + λ'_i`, where `λ'_j` is the number of parts of `λ` that are `≥ j`. -/
def conjPartialSum (parts : Multiset ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 i, (parts.filter (j ≤ ·)).card

/-- `Ẑ_n(t; q)`: the cycle indicator with `t_{f,λ}` specialized to `t_f^{|λ|}`. -/
noncomputable def matrixCycleIndicatorHat (n : ℕ) : MvPolynomial (MonicIrreducible F) ℚ :=
  MvPolynomial.aeval (fun p : MonicIrreducible F × Par => MvPolynomial.X p.1 ^ p.2.1)
    (matrixCycleIndicator F n)

/-- `β*(n, q)`: the number of monic irreducible polynomials `f ≠ z` of degree `n` over `F_q`. -/
noncomputable def numMonicIrreducibleNeX (n : ℕ) : ℕ :=
  Set.ncard {f : F[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧ f ≠ X}

end CycleIndicator

/-! ## Chapter 2 -/

/-! ### The weighted counts `f_=`, `f_≥`, `f_≤` (Section 2.1) -/

section Sieve

open Finset

variable {A S G : Type*} [Fintype A] [DecidableEq S] [AddCommMonoid G]

/-- `f_=(T)`: the `w`-weighted number of objects `x ∈ A` having exactly the properties in `T`,
where `P x` is the set of properties of `x`. -/
def weightExact (P : A → Finset S) (w : A → G) (T : Finset S) : G :=
  ∑ x with P x = T, w x

/-- `f_≥(T)`: the `w`-weighted number of objects having at least the properties in `T`. -/
def weightAtLeast (P : A → Finset S) (w : A → G) (T : Finset S) : G :=
  ∑ x with T ⊆ P x, w x

/-- `f_≤(T)`: the `w`-weighted number of objects having at most the properties in `T`. -/
def weightAtMost (P : A → Finset S) (w : A → G) (T : Finset S) : G :=
  ∑ x with P x ⊆ T, w x

end Sieve

/-! ### The maps `φ`, `ψ` of Theorem 2.1.1 (Section 2.1) -/

section SubsetSums

open Finset

variable {S K : Type*} [Fintype S] [DecidableEq S]

/-- `φ f (T) = ∑_{Y ⊇ T} f(Y)` (equation (2.1)). -/
def supersetSum [AddCommMonoid K] (f : Finset S → K) (T : Finset S) : K :=
  ∑ Y with T ⊆ Y, f Y

/-- `ψ f (T) = ∑_{Y ⊇ T} (-1)^{#(Y - T)} f(Y)` (proof of Theorem 2.1.1). -/
def supersetAltSum [AddCommGroup K] (f : Finset S → K) (T : Finset S) : K :=
  ∑ Y with T ⊆ Y, (-1 : ℤ) ^ #(Y \ T) • f Y

end SubsetSums

/-! ### The index sequence of Proposition 2.2.6 (Section 2.2) -/

section Boundary

/-- For properties `P_1, …, P_n` (indexed by `Fin n`, the index `i` standing for `P_{i+1}`) and
`T = {P_{s_1}, …, P_{s_k}}` with `1 ≤ s_1 < ⋯ < s_k ≤ n`, the sequence
`s_0 = 0, s_1, …, s_k, s_{k+1} = n`: `boundarySeq T i = s_i` for `0 ≤ i ≤ k + 1`. -/
def boundarySeq {n : ℕ} (T : Finset (Fin n)) (i : ℕ) : ℕ :=
  ((0 :: (T.sort (· ≤ ·)).map fun s : Fin n => s.val + 1) ++ [n]).getD i 0

end Boundary

/-! ### Rook numbers, hit numbers and Ferrers boards (Sections 2.3-2.4) -/

section Rooks

open Finset Polynomial

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A set of squares is nonattacking if no two of its squares share a coordinate. -/
def IsNonattacking (C : Finset (α × β)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

instance (C : Finset (α × β)) : Decidable (IsNonattacking C) := by
  unfold IsNonattacking; infer_instance

/-- The rook number `r_k(B)`: the number of ways to place `k` nonattacking rooks on `B`. -/
def rookNumber (B : Finset (α × β)) (k : ℕ) : ℕ :=
  #{C ∈ B.powersetCard k | IsNonattacking C}

/-- The rook polynomial `r_B(x) = ∑_k r_k(B) x^k`. -/
noncomputable def rookPolynomial (B : Finset (α × β)) : ℤ[X] :=
  ∑ k ∈ range (B.card + 1), C (rookNumber B k : ℤ) * X ^ k

/-- The hit number `N_j(B)`: the number of `w ∈ S_n` whose graph `{(i, w i)}` meets `B` in exactly
`j` squares. -/
def hitNumber {n : ℕ} (B : Finset (Fin n × Fin n)) (j : ℕ) : ℕ :=
  #{w : Equiv.Perm (Fin n) | #{p ∈ B | w p.1 = p.2} = j}

/-- The hit polynomial `N_n(x) = ∑_j N_j(B) x^j`. -/
noncomputable def hitPolynomial {n : ℕ} (B : Finset (Fin n × Fin n)) : ℤ[X] :=
  ∑ j ∈ range (n + 1), C (hitNumber B j : ℤ) * X ^ j

/-- The Ferrers board of shape `(b_1, …, b_m)`: the squares `(i, j)` with `1 ≤ i ≤ m` and
`1 ≤ j ≤ b_i` (column `i`, row `j`, cartesian coordinates). The shape is meant nondecreasing. -/
def ferrersBoard (b : List ℕ) : Finset (ℕ × ℕ) :=
  (range b.length).biUnion fun i => (Icc 1 (b.getD i 0)).image fun j => (i + 1, j)

end Rooks

section Menage

open Finset Polynomial

/-- The ménage board `{(i, i), (i, i + 1 mod n) : i ∈ [n]}` of Example 2.3.3, 0-indexed. -/
def menageBoard (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.image (fun i => (i, i)) ∪ univ.image (fun i => (i, finRotate n i))

/-- The `k`-subsets of `m` points `0, 1, …, m - 1` arranged in a circle with no two consecutive
points (`i` and `i + 1 mod m`) both chosen. -/
def circularNonconsecutive (m k : ℕ) : Finset (Finset (Fin m)) :=
  {S ∈ (univ : Finset (Fin m)).powersetCard k | ∀ i ∈ S, finRotate m i ∉ S}

open Classical in
/-- `f(c_1, …, c_m)` of Theorem 2.4.4: the number of Ferrers boards with no empty columns having
the same rook polynomial as the Ferrers board of shape `c`. A Ferrers board with no empty columns
is a partition of its number of squares, read with its columns in increasing order; since `r_1` is
the number of squares, only partitions of `c.sum` can qualify. -/
noncomputable def numSameRook (c : List ℕ) : ℕ :=
  #{p : Nat.Partition c.sum |
    rookPolynomial (ferrersBoard (p.parts.sort (· ≤ ·))) = rookPolynomial (ferrersBoard c)}

end Menage

/-! ### Unimodal sequences and V-partitions (Section 2.5) -/

section Unimodal

open Finset

/-- A list `d₁ ⋯ d_m` is unimodal if `d₁ ≤ ⋯ ≤ d_j ≥ d_{j+1} ≥ ⋯ ≥ d_m` for some `j ∈ [m]`; here
`j + 1` is the book's `j`. The empty list is not unimodal. -/
def IsUnimodal (l : List ℕ) : Prop :=
  ∃ j < l.length, (l.take (j + 1)).Pairwise (· ≤ ·) ∧ (l.drop j).Pairwise (· ≥ ·)

instance (l : List ℕ) : Decidable (IsUnimodal l) := by
  unfold IsUnimodal; infer_instance

/-- `u(n)`: the number of unimodal sequences of weight `n`, i.e. of compositions of `n` whose
sequence of parts is unimodal. In particular `u(0) = 0`. -/
def numUnimodal (n : ℕ) : ℕ :=
  #{α : Composition n | IsUnimodal α.blocks}

/-- `D_n`: the double partitions of `n`, i.e. the pairs `(a, b)` of partitions with
`∑ aᵢ + ∑ bᵢ = n`, each recorded by its multiset of nonzero parts. -/
def doublePartitions (n : ℕ) : Finset (Multiset ℕ × Multiset ℕ) :=
  (antidiagonal n).biUnion fun p =>
    ((univ : Finset (Nat.Partition p.1)) ×ˢ (univ : Finset (Nat.Partition p.2))).image
      fun q => (q.1.parts, q.2.parts)

/-- `V_n`: the V-partitions of `n`, i.e. the arrays (2.27) with root `c`, top row
`c ≥ a₁ ≥ a₂ ≥ ⋯`, bottom row `c ≥ b₁ ≥ b₂ ≥ ⋯` and `c + ∑ aᵢ + ∑ bᵢ = n`, recorded as
`(c, a, b)` with `a`, `b` the multisets of nonzero terms of the two rows. -/
def vPartitions (n : ℕ) : Finset (ℕ × Multiset ℕ × Multiset ℕ) :=
  (range (n + 1)).biUnion fun c =>
    ((doublePartitions (n - c)).filter fun ab => (∀ x ∈ ab.1, x ≤ c) ∧ ∀ x ∈ ab.2, x ≤ c).image
      fun ab => (c, ab)

/-- `v(n) = #V_n`: the number of V-partitions of `n`. In particular `v(0) = 1`. -/
def numVPartitions (n : ℕ) : ℕ :=
  #(vPartitions n)

end Unimodal

/-! ### Sign-reversing involutions (Section 2.6) -/

/-- `τ` is a sign-reversing involution of `X = X⁺ ⊔ X⁻`, where `X⁺ = {x ∈ X | pos x}`: it maps
`X` to itself, is an involution there, sends each non-fixed point to a point of the opposite sign
(condition (a) of p. 243), and fixes only positive points (condition (b)). -/
structure IsSignReversingInvolution {ι : Type*} (X : Finset ι) (pos : ι → Prop) (τ : ι → ι) :
    Prop where
  mapsTo : ∀ x ∈ X, τ x ∈ X
  involutive : ∀ x ∈ X, τ (τ x) = x
  sign_reversing : ∀ x ∈ X, τ x ≠ x → (pos (τ x) ↔ ¬ pos x)
  fixed_pos : ∀ x ∈ X, τ x = x → pos x

section InvolutionPrinciple

variable {ι κ : Type*} (τ : ι → ι) (τ' : κ → κ) (f : ι ≃ κ)

open Classical in
/-- The involution-principle map `g` of (2.32): `g x = f ((τ f⁻¹ τ' f)ⁿ x)` for the least `n ≥ 0`
with this point fixed by `τ'` (and `f x` if there is none, which does not happen on `Fix τ`). -/
noncomputable def involutionPrincipleMap (x : ι) : κ :=
  if h : ∃ n, τ' (f ((τ ∘ f.symm ∘ τ' ∘ f)^[n] x)) = f ((τ ∘ f.symm ∘ τ' ∘ f)^[n] x) then
    f ((τ ∘ f.symm ∘ τ' ∘ f)^[Nat.find h] x)
  else f x

end InvolutionPrinciple

section SieveEquivalence

variable {ι κ : Type*} (Y : Set ι) (Y' : Set κ) (f : ι ≃ κ) (g : Y ≃ Y')

open Classical in
/-- One step `x ↦ g⁻¹ (f x)` of the iteration (2.33), made total: it is `x` itself when `f x ∉ Y'`,
where `g⁻¹ (f x)` is undefined. -/
noncomputable def sieveStep (x : ι) : ι :=
  if hx : f x ∈ Y' then (g.symm ⟨f x, hx⟩ : ι) else x

open Classical in
/-- The sieve-equivalence map `h` of (2.33): `h x = f ((g⁻¹ f)ⁿ x)` for the least `n ≥ 0` with this
point outside `Y'` (and `f x` if there is none, which does not happen outside `Y`). -/
noncomputable def sieveEquivalenceMap (x : ι) : κ :=
  if h : ∃ n, f ((sieveStep Y Y' f g)^[n] x) ∉ Y' then
    f ((sieveStep Y Y' f g)^[Nat.find h] x)
  else f x

end SieveEquivalence

/-! ### Nonintersecting lattice paths (Section 2.7) -/

section LatticePathDeterminants

open Finset

/-- A lattice path in `ℕ²` with steps `(1, 0)` and `(0, -1)`: a lattice path of Section 1.2 in
`ℤ²` with these steps, all of whose vertices have nonnegative coordinates. -/
def IsRightDownPath (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) : Prop :=
  IsLatticePath ({![1, 0], ![0, -1]} : Set (Fin 2 → ℤ)) p.2 ∧ ∀ r c, 0 ≤ p.2 r c

/-- The weight `Λ(L)` of a lattice path: the product, over its horizontal steps
`(i, j) → (i + 1, j)`, of the indeterminate `x_j`. -/
noncomputable def pathWeight (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) : MvPolynomial ℕ ℤ :=
  ∏ r : Fin p.1 with p.2 r.succ - p.2 r.castSucc = ![1, 0],
    MvPolynomial.X (p.2 r.castSucc 1).toNat

/-- The weight `Λ(L)` of an `n`-path `L = (L₁, …, L_n)`: the product of the weights of its
paths. -/
noncomputable def nPathWeight {n : ℕ} (L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :
    MvPolynomial ℕ ℤ :=
  ∏ i, pathWeight (L i)

/-- The set `A(α, β, γ, δ)` of `n`-paths of type `(α, β, γ, δ)`: `L_i` is a lattice path in `ℕ²`
with steps `(1, 0)`, `(0, -1)` from `(β_i, γ_i)` to `(α_i, δ_i)`. -/
def nPathsOfType {n : ℕ} (α β γ δ : Fin n → ℕ) :
    Set (Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :=
  {L | ∀ i, IsRightDownPath (L i) ∧ (L i).2 0 = ![(β i : ℤ), γ i] ∧
    (L i).2 (Fin.last (L i).1) = ![(α i : ℤ), δ i]}

/-- The polynomial `h(m; γ, δ) = ∑ x_{k₁} x_{k₂} ⋯ x_{k_m}`, summed over the integer sequences
`γ ≥ k₁ ≥ k₂ ≥ ⋯ ≥ k_m ≥ δ`; it is `0` when `m < 0`, and for `m = 0` it is `1` if `γ ≥ δ` and
`0` otherwise. -/
noncomputable def chainSum (m : ℤ) (γ δ : ℕ) : MvPolynomial ℕ ℤ :=
  if m < 0 then 0 else
    ∑ k : Fin m.toNat → Fin (γ + 1) with
        (∀ a b, a ≤ b → k b ≤ k a) ∧ (∀ a, δ ≤ (k a : ℕ)) ∧ δ ≤ γ,
      ∏ a, MvPolynomial.X (k a : ℕ)

/-- An `n`-path is intersecting if two of its paths, `L_i` and `L_j` with `i ≠ j`, have a point
in common. -/
def IsIntersecting {n : ℕ} (L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ s t, (L i).2 s = (L j).2 t

/-- The set `B(α, β, γ, δ)` of nonintersecting `n`-paths of type `(α, β, γ, δ)`. -/
def nonintersectingNPaths {n : ℕ} (α β γ δ : Fin n → ℕ) :
    Set (Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :=
  {L | L ∈ nPathsOfType α β γ δ ∧ ¬ IsIntersecting L}

/-- The weight sum `B(α, β, γ, δ) = ∑_{L ∈ B(α, β, γ, δ)} Λ(L)`. -/
noncomputable def nonintersectingWeight {n : ℕ} (α β γ δ : Fin n → ℕ) : MvPolynomial ℕ ℤ :=
  ∑ᶠ L ∈ nonintersectingNPaths α β γ δ, nPathWeight L

end LatticePathDeterminants

/-! ## Chapter 3 -/

/-! ### Posets: chains, ranks, lattices, order complexes, flag vectors (Sections 3.1-3.13) -/

section PosetGraded

open Finset Polynomial Order IncidenceAlgebra

/-! ### Chains, gradings and ranks (Sections 3.1-3.2) -/

section Chains

variable {α : Type*} [PartialOrder α]

/-- A saturated chain: no element can be inserted between two of its elements keeping it a
chain (p. 280). -/
def IsSaturatedChain (C : Set α) : Prop :=
  IsChain (· ≤ ·) C ∧
    ∀ u ∉ C, ∀ s ∈ C, ∀ t ∈ C, s < u → u < t → ¬ IsChain (· ≤ ·) (insert u C)

/-- `P` is graded of rank `n`: every maximal chain has `n + 1` elements (p. 281). -/
def IsGradedOfRank (α : Type*) [PartialOrder α] (n : ℕ) : Prop :=
  ∀ C : Set α, IsMaxChain (· ≤ ·) C → C.encard = n + 1

/-- `P` (possibly infinite) is graded: every element has finite height and covers raise the
height by one (p. 281). -/
def IsGraded (α : Type*) [PartialOrder α] : Prop :=
  (∀ s : α, height s ≠ ⊤) ∧ ∀ s t : α, s ⋖ t → height t = height s + 1

/-- The rank `ρ(s)` of an element, its height (p. 281). -/
noncomputable def posetRank (s : α) : ℕ := (height s).toNat

/-- The length `ℓ(P)` of a finite poset, `0` for the empty poset (p. 281). -/
noncomputable def posetLength (α : Type*) [PartialOrder α] : ℕ :=
  ((krullDim α).unbotD 0).toNat

/-- `ℓ(s,t)`, the length of the interval `[s,t]` (p. 281). -/
noncomputable def intervalLength (s t : α) : ℕ := posetLength (Set.Icc s t)

/-- The rank-generating function `F(P,x) = ∑_{s ∈ P} x^{ρ(s)}` of a finite poset (p. 281). -/
noncomputable def rankGenFun (R : Type*) [Semiring R] (α : Type*) [PartialOrder α] [Fintype α] :
    R[X] :=
  ∑ s : α, X ^ posetRank s

/-- The rank-generating series `F(P,q) = ∑ᵢ pᵢ qⁱ`, `pᵢ` the number of elements of rank `i`
(p. 282). -/
noncomputable def rankGenSeries (R : Type*) [Semiring R] (α : Type*) [PartialOrder α] :
    PowerSeries R :=
  PowerSeries.mk fun i => (Nat.card {s : α // posetRank s = i} : R)

/-- The number of maximal chains of `P`. -/
noncomputable def numMaxChains (α : Type*) [PartialOrder α] : ℕ :=
  Nat.card {C : Set α // IsMaxChain (· ≤ ·) C}

/-- The number of multichains `s = s₀ ≤ s₁ ≤ ⋯ ≤ s_k = u` of length `k` from `s` to `u`
(p. 282). -/
noncomputable def multichainCount (s u : α) (k : ℕ) : ℕ :=
  Nat.card {f : Fin (k + 1) → α // Monotone f ∧ f 0 = s ∧ f (Fin.last k) = u}

/-- The number of chains `s = s₀ < s₁ < ⋯ < s_k = u` of length `k` from `s` to `u`. -/
noncomputable def chainCount (s u : α) (k : ℕ) : ℕ :=
  Nat.card {f : Fin (k + 1) → α // StrictMono f ∧ f 0 = s ∧ f (Fin.last k) = u}

end Chains

/-- `P̂`, the poset `P` with a new `0̂` and `1̂` adjoined (p. 280). A type synonym of
`WithBot (WithTop α)`, so that its interval structure is the one given below. -/
def Hat (α : Type*) : Type _ := WithBot (WithTop α)

namespace Hat

variable (α : Type*)

instance [PartialOrder α] : PartialOrder (Hat α) :=
  inferInstanceAs (PartialOrder (WithBot (WithTop α)))

instance [PartialOrder α] : BoundedOrder (Hat α) :=
  inferInstanceAs (BoundedOrder (WithBot (WithTop α)))

instance [DecidableEq α] : DecidableEq (Hat α) :=
  inferInstanceAs (DecidableEq (WithBot (WithTop α)))

instance [Fintype α] : Fintype (Hat α) := inferInstanceAs (Fintype (WithBot (WithTop α)))

open Classical in
noncomputable instance [PartialOrder α] [Fintype α] : LocallyFiniteOrder (Hat α) :=
  Fintype.toLocallyFiniteOrder

end Hat

/-! ### Lattices, order ideals and linear extensions (Sections 3.3-3.5) -/

section Lattices

/-- A relatively complemented lattice: every interval `[a,b]` is complemented (p. 287). -/
def IsRelativelyComplemented (α : Type*) [Lattice α] : Prop :=
  ∀ a b : α, a ≤ b → ∀ x, a ≤ x → x ≤ b → ∃ y, a ≤ y ∧ y ≤ b ∧ x ⊓ y = a ∧ x ⊔ y = b

/-- A finite geometric lattice: (weakly upper) semimodular and atomistic, every element a join
of atoms (p. 288). -/
class IsGeometricLattice (α : Type*) [Lattice α] [OrderBot α] : Prop
    extends IsWeakUpperModularLattice α, IsAtomistic α

/-- A poset is geometric when some lattice structure with the same order is a geometric
lattice (p. 288). -/
def IsGeometricPoset (α : Type*) [PartialOrder α] : Prop :=
  ∃ (L : Lattice α) (B : @OrderBot α (@Preorder.toLE α (@PartialOrder.toPreorder α
      L.toPartialOrder))), L.toPartialOrder = ‹PartialOrder α› ∧ @IsGeometricLattice α L B

variable (α : Type*) [PartialOrder α]

/-- `J_f(P)`, the finite order ideals of `P`, a sublattice of `J(P)` (p. 291). -/
def finiteLowerSets : Sublattice (LowerSet α) where
  carrier := {I | (I : Set α).Finite}
  supClosed' := fun I hI J hJ => by simpa [LowerSet.coe_sup] using hI.union hJ
  infClosed' := fun I hI _ _ => by simpa [LowerSet.coe_inf] using hI.subset Set.inter_subset_left

variable [Fintype α] [DecidableEq α] [DecidableLE α]

/-- The linear extensions `σ : P → [p]` of `P`, with labels `0, …, p - 1` (p. 295). -/
def linearExtensions : Finset (α ≃ Fin (Fintype.card α)) :=
  univ.filter fun σ => Monotone σ

/-- `e(P)`, the number of linear extensions of `P` (p. 295). -/
def numLinearExtensions : ℕ := #(linearExtensions α)

/-- The number of order-preserving maps from `P` to the chain `m = {1 < ⋯ < m}` (p. 295). -/
def numOrderPreservingMaps (m : ℕ) : ℕ := #{f : α → Fin m | Monotone f}

/-- The number of surjective order-preserving maps from `P` to the chain `m` (p. 295). -/
def numSurjOrderPreservingMaps (m : ℕ) : ℕ :=
  #{f : α → Fin m | Monotone f ∧ Function.Surjective f}

end Lattices

/-! ### Order complexes and Eulerian posets (Sections 3.6-3.8) -/

section Eulerian

/-- The reduced Euler characteristic `χ̃(Δ) = ∑_{F ∈ Δ} (-1)^{dim F}`, where `dim F = #F - 1`
and the empty face is counted (p. 308). -/
def reducedEulerChar {V : Type*} (Δ : Finset (Finset V)) : ℤ := ∑ F ∈ Δ, (-1) ^ (#F + 1)

/-- The order complex `Δ(P)`: the chains of `P`, the empty chain included (p. 308). -/
def orderComplex (α : Type*) [PartialOrder α] [Fintype α] [DecidableLE α] : Finset (Finset α) :=
  univ.filter fun C => ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

variable (α : Type*) [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- The Möbius function of `P` alternates in sign: `(-1)^{ℓ(s,t)} μ(s,t) ≥ 0` for `s ≤ t`
(p. 311). -/
def MobiusAlternates : Prop :=
  ∀ s t : α, s ≤ t → 0 ≤ (-1) ^ intervalLength s t * mu ℤ s t

/-- An Eulerian poset: a finite graded poset with `0̂` and `1̂` whose Möbius function is
`μ(s,t) = (-1)^{ℓ(s,t)}` (p. 310). -/
def IsEulerian [Fintype α] [BoundedOrder α] : Prop :=
  (∃ n, IsGradedOfRank α n) ∧ ∀ s t : α, s ≤ t → mu ℤ s t = (-1) ^ intervalLength s t

end Eulerian

/-! ### Zeta polynomials and flag vectors (Sections 3.12-3.14) -/

section Flags

variable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

/-- The number of multichains `t₁ ≤ ⋯ ≤ t_k` in `P` (the book's `Z(P, k+1)`, p. 333). -/
def numMultichains (k : ℕ) : ℕ := #{f : Fin k → α | Monotone f}

/-- The zeta polynomial, by (3.51): `Z(P,n) = ∑_{i ≥ 2} b_i (n-2 choose i-2)`, where `b_i` is
the number of chains `t₁ < ⋯ < t_{i-1}` of `P` (p. 333). -/
noncomputable def zetaPolynomial : ℚ[X] :=
  ∑ i ∈ range (Fintype.card α + 1),
    C ((chainCount (⊥ : Hat α) ⊤ (i + 2) : ℚ) / i.factorial) * (descPochhammer ℚ i).comp (X - 2)

/-- The order polynomial `Ω_P`, whose value at `m` is the number of order-preserving maps
`P → m` (p. 334). -/
noncomputable def orderPolynomial : ℚ[X] :=
  ∑ s ∈ range (Fintype.card α + 1),
    C ((numSurjOrderPreservingMaps α s : ℚ) / s.factorial) * descPochhammer ℚ s

/-- The rank-selected subposet `P_S = {t : ρ(t) ∈ S}` (p. 335). -/
noncomputable def rankSelected (S : Finset ℕ) : Finset α := by
  classical exact univ.filter fun t => posetRank t ∈ S

/-- The flag `f`-vector `α_P(S)`, the number of maximal chains of `P_S` (p. 335). -/
noncomputable def flagF (S : Finset ℕ) : ℕ := numMaxChains (rankSelected α S)

/-- The flag `h`-vector, (3.52): `β_P(S) = ∑_{T ⊆ S} (-1)^{#(S-T)} α_P(T)` (p. 335). -/
noncomputable def flagH (S : Finset ℕ) : ℤ :=
  ∑ T ∈ S.powerset, (-1) ^ #(S \ T) * (flagF α T : ℤ)

variable {α} in
/-- The Jordan–Hölder set `L(P,ω) = {ω ∘ σ⁻¹ : σ a linear extension}` of a labeling
`ω : P ≃ [p]` (labels `0, …, p - 1`): `w ∈ L(P,ω)` iff `t ↦ w⁻¹(ω t)` is order-preserving
(p. 336). -/
def jordanHolderSet {p : ℕ} (ω : α ≃ Fin p) : Finset (Equiv.Perm (Fin p)) :=
  univ.filter fun w => Monotone (⇑w.symm ∘ ⇑ω)

end Flags

end PosetGraded

/-! ### Lattices as properties of a poset (Section 3.3) -/

section PosetLattice

variable {α : Type*}

section Poset

variable [PartialOrder α]

/-- A *lattice* (p. 285), as a property of a poset: every pair of elements `s, t` has a least
upper bound `s ∨ t` and a greatest lower bound `s ∧ t`. -/
def IsLatticePoset (α : Type*) [PartialOrder α] : Prop :=
  ∀ s t : α, (∃ u, IsLUB {s, t} u) ∧ ∃ u, IsGLB {s, t} u

/-- A *meet-semilattice* (p. 286), as a property of a poset: every pair of elements has a greatest
lower bound. -/
def IsMeetSemilatticePoset (α : Type*) [PartialOrder α] : Prop :=
  ∀ s t : α, ∃ u, IsGLB {s, t} u

/-- A *join-semilattice* (p. 286), as a property of a poset: every pair of elements has a least
upper bound. -/
def IsJoinSemilatticePoset (α : Type*) [PartialOrder α] : Prop :=
  ∀ s t : α, ∃ u, IsLUB {s, t} u

end Poset

end PosetLattice

/-! ### The lattice of flats of a finite set of vectors (Section 3.3) -/

section PosetFlats

variable (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The lattice `L(S)` (p. 288) of a finite subset `S` of a vector space `V` over `K`: the
subsets of `S` of the form `S ∩ W` with `W` a linear subspace of `V`, ordered by inclusion. -/
def Flats (S : Finset V) : Type _ :=
  {T : Finset V // ∃ W : Submodule K V, (T : Set V) = (S : Set V) ∩ (W : Set V)}

namespace Flats

variable {K} {S : Finset V}

instance : CoeOut (Flats K S) (Finset V) := ⟨Subtype.val⟩

instance : PartialOrder (Flats K S) := Subtype.partialOrder _

/-- A flat of `S` is a subset of `S`. -/
theorem subset_ground (T : Flats K S) : (T : Finset V) ⊆ S :=
  sorry

/-- A subset `T ⊆ S` is a flat iff it contains every element of `S` in its span. -/
theorem exists_eq_inter_iff (T : Finset V) :
    (∃ W : Submodule K V, (T : Set V) = (S : Set V) ∩ (W : Set V)) ↔
      (T : Set V) ⊆ S ∧ (S : Set V) ∩ (Submodule.span K (T : Set V) : Set V) ⊆ T :=
  sorry

open Classical in
/-- The closure `S ∩ span A` of a set `A` of vectors, as a flat. -/
noncomputable def closure (S : Finset V) (A : Set V) : Flats K S :=
  ⟨S.filter (· ∈ Submodule.span K A), Submodule.span K A, by ext; simp⟩

/-- A vector lies in the closure of `A` exactly when it lies in `S` and in the span of `A`. -/
@[simp]
theorem mem_closure {A : Set V} {x : V} :
    x ∈ (closure (K := K) S A : Finset V) ↔ x ∈ S ∧ x ∈ Submodule.span K A :=
  sorry

/-- The closure of `A` lies below every flat that contains `A`. -/
theorem closure_le {A : Set V} {T : Flats K S} (h : A ⊆ (T : Finset V)) : closure S A ≤ T :=
  sorry

/-- A subset `A` of `S` is contained in its closure. -/
theorem subset_closure {A : Set V} (hA : A ⊆ S) : A ⊆ (closure (K := K) S A : Finset V) :=
  sorry

open Classical in
noncomputable instance : Lattice (Flats K S) where
  inf T T' := ⟨(T : Finset V) ∩ T', by
    obtain ⟨W, hW⟩ := T.2
    obtain ⟨W', hW'⟩ := T'.2
    refine ⟨W ⊓ W', ?_⟩
    rw [Finset.coe_inter, hW, hW', Submodule.coe_inf]
    exact (Set.inter_inter_distrib_left _ _ _).symm⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Finset.subset_inter h₁ h₂
  sup T T' := closure S ((T : Set V) ∪ T')
  le_sup_left T T' := subset_closure
    (Set.union_subset T.subset_ground T'.subset_ground) |>.trans' Set.subset_union_left
  le_sup_right T T' := subset_closure
    (Set.union_subset T.subset_ground T'.subset_ground) |>.trans' Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := closure_le (Set.union_subset h₁ h₂)

/-- The least flat `S ∩ {0}`. -/
noncomputable instance : OrderBot (Flats K S) where
  bot := closure S ∅
  bot_le T x hx := by
    obtain ⟨W, hW⟩ := T.2
    rw [mem_closure, Submodule.span_empty, Submodule.mem_bot] at hx
    have : x ∈ (T : Set V) := by
      rw [hW]
      exact ⟨hx.1, hx.2 ▸ W.zero_mem⟩
    exact this

end Flats

end PosetFlats

/-! ### Chain counts (Section 3.6) -/

section PosetChains

open Finset IncidenceAlgebra

/-- The total number of chains `s = s₀ < s₁ < ⋯ < s_k = u` from `s` to `u`, of any length `k`
(a chain of `[s,u]` has at most `#[s,u]` elements, so `k < #[s,u]`). -/
noncomputable def totalChainCount {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    (s u : α) : ℕ :=
  ∑ k ∈ range #(Icc s u), chainCount s u k

end PosetChains

/-! ### The Möbius algebra (Section 3.9) -/

section IncidenceAlgebraMoebiusAlgebra

open Finset Polynomial IncidenceAlgebra

/-- A type synonym for `L` carrying the commutative monoid `(L, ⊓, ⊤)`. -/
def MeetMonoid (L : Type*) : Type _ := L

namespace MeetMonoid

variable {L : Type*}

/-- The identity map from `L` to its meet monoid. -/
def toMeet : L ≃ MeetMonoid L := Equiv.refl _

/-- The identity map from the meet monoid of `L` to `L`. -/
def ofMeet : MeetMonoid L ≃ L := Equiv.refl _

instance [SemilatticeInf L] [OrderTop L] : CommMonoid (MeetMonoid L) where
  mul a b := toMeet (ofMeet a ⊓ ofMeet b)
  one := toMeet ⊤
  mul_assoc a b c := inf_assoc (ofMeet a) (ofMeet b) (ofMeet c)
  one_mul a := top_inf_eq (ofMeet a)
  mul_one a := inf_top_eq (ofMeet a)
  mul_comm a b := inf_comm (ofMeet a) (ofMeet b)

end MeetMonoid

open MeetMonoid

/-- The Möbius algebra `A(L, K)` (Definition 3.9.1): the free `K`-module on `L` with the
bilinear product `s · t = s ⊓ t`, that is, the monoid algebra of `(L, ⊓, ⊤)`. -/
abbrev MoebiusAlgebra (L K : Type*) [Lattice L] [OrderTop L] [CommRing K] : Type _ :=
  MonoidAlgebra K (MeetMonoid L)

variable {L : Type*} [Lattice L] [BoundedOrder L] (K : Type*) [CommRing K]

/-- The basis element `t` of `A(L, K)`. -/
noncomputable def moebiusOf (t : L) : MoebiusAlgebra L K :=
  MonoidAlgebra.single (toMeet t) 1

variable [Fintype L] [DecidableEq L] [DecidableLE L] [LocallyFiniteOrder L]

/-- The element `δ_t = ∑_{s ≤ t} μ(s, t) s` of the Möbius algebra. -/
noncomputable def moebiusDelta (t : L) : MoebiusAlgebra L K :=
  ∑ s with s ≤ t, mu K s t • moebiusOf K s

end IncidenceAlgebraMoebiusAlgebra

/-! ### Hyperplane arrangements (Section 3.11) -/

section HyperplaneArrangement

open Module Polynomial Finset Pointwise

/-! ### Hyperplanes and arrangements (p. 321) -/

section Field

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A (finite) **hyperplane arrangement** (p. 321): a finite set of affine hyperplanes of a
nonempty ambient flat, that is, nonempty flats contained in the ambient flat whose direction has
codimension one in the ambient direction. The book's arrangement in `V` is `ambient = ⊤`. -/
structure Arrangement (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The ambient flat (the book's `V`). -/
  ambient : AffineSubspace K V
  /-- The hyperplanes of the arrangement. -/
  hyperplanes : Finset (AffineSubspace K V)
  nonempty_ambient : (ambient : Set V).Nonempty
  le_ambient : ∀ H ∈ hyperplanes, H ≤ ambient
  nonempty_hyp : ∀ H ∈ hyperplanes, (H : Set V).Nonempty
  finrank_hyp : ∀ H ∈ hyperplanes, finrank K H.direction + 1 = finrank K ambient.direction

namespace Arrangement

variable {K} (A : Arrangement K V)

/-- The **dimension** `dim(A)` of an arrangement (p. 321): the dimension of its ambient flat. -/
noncomputable def dim : ℕ := finrank K A.ambient.direction

/-- The intersection `⋂_{H ∈ B} H` (inside the ambient flat) of a set `B` of hyperplanes; the
empty intersection is the ambient flat. -/
def meet (B : Finset (AffineSubspace K V)) : AffineSubspace K V := A.ambient ⊓ B.inf id

/-- A set `B` of hyperplanes is **central** (p. 322) if `⋂_{H ∈ B} H ≠ ∅`. -/
def IsCentralSubset (B : Finset (AffineSubspace K V)) : Prop := (A.meet B : Set V).Nonempty

/-- An arrangement is **central** (p. 322) if `⋂_{H ∈ A} H ≠ ∅`. -/
def IsCentral : Prop := A.IsCentralSubset A.hyperplanes

/-- The flats of `A`: all nonempty intersections of hyperplanes of `A`, the ambient flat (the
empty intersection) included. -/
noncomputable def flats : Finset (AffineSubspace K V) := by
  classical exact (A.hyperplanes.powerset.filter A.IsCentralSubset).image A.meet

/-- The **intersection poset** `L(A)` (p. 322): the flats of `A` ordered by reverse inclusion. -/
def L : Type _ := {s : (AffineSubspace K V)ᵒᵈ // OrderDual.ofDual s ∈ A.flats}

noncomputable instance : PartialOrder A.L := Subtype.partialOrder _

instance : Finite A.L :=
  Finite.of_injective (fun t : A.L => (⟨OrderDual.ofDual t.1, t.2⟩ : A.flats))
    (fun _ _ h => Subtype.ext (congrArg Subtype.val h))

noncomputable instance : Fintype A.L := Fintype.ofFinite _

noncomputable instance : DecidableEq A.L := Classical.decEq _

noncomputable instance : LocallyFiniteOrder A.L := by
  classical exact Fintype.toLocallyFiniteOrder

/-- The ambient space, the empty intersection, is a flat of `A`. -/
theorem ambient_mem_flats : A.ambient ∈ A.flats :=
  sorry

/-- The bottom element `0̂ = V` of `L(A)`. -/
def bot : A.L := ⟨OrderDual.toDual A.ambient, A.ambient_mem_flats⟩

/-- The dimension of a flat of `A`. -/
noncomputable def flatDim (t : A.L) : ℕ := finrank K (OrderDual.ofDual t.1).direction

/-- The **characteristic polynomial** `χ_A(x) = ∑_{t ∈ L(A)} μ(0̂, t) x^{dim t}` (p. 322). -/
noncomputable def charPoly : ℤ[X] :=
  ∑ t : A.L, C (IncidenceAlgebra.mu ℤ A.bot t) * X ^ A.flatDim t

/-- The lineality space of `A`: the common direction of the ambient flat and of all hyperplanes
(the orthogonal complement, for `ambient = ⊤` in an inner product space, of the span of the
normals). -/
def lineality : Submodule K V := A.ambient.direction ⊓ A.hyperplanes.inf (·.direction)

/-- The **rank** `rank(A)` (p. 321): the dimension of the span of the normals, that is
`dim(A)` minus the dimension of the lineality space. -/
noncomputable def rank : ℕ := A.dim - finrank K A.lineality

/-- The **rank** `rank(B)` of a set `B` of hyperplanes of `A` (p. 323): the rank of the
subarrangement `B`. -/
noncomputable def rankOf (B : Finset (AffineSubspace K V)) : ℕ :=
  A.dim - finrank K (A.ambient.direction ⊓ B.inf (·.direction) : Submodule K V)

/-- The **subarrangement** of `A` formed by a subset `B ⊆ A` (p. 324). -/
def sub (B : Finset (AffineSubspace K V)) (hB : B ⊆ A.hyperplanes) : Arrangement K V where
  ambient := A.ambient
  hyperplanes := B
  nonempty_ambient := A.nonempty_ambient
  le_ambient H hH := A.le_ambient H (hB hH)
  nonempty_hyp H hH := A.nonempty_hyp H (hB hH)
  finrank_hyp H hH := A.finrank_hyp H (hB hH)

/-- The **deletion** `A' = A − {H₀}` of the triple `(A, A', A'')` with distinguished hyperplane
`H₀` (p. 324). -/
noncomputable def deletion (H₀ : AffineSubspace K V) : Arrangement K V := by
  classical exact A.sub (A.hyperplanes.erase H₀) (Finset.erase_subset _ _)

/-- Intersecting a hyperplane `H` of the ambient flat `s` with a flat `t ≤ s` not contained in
`H`, and meeting it, drops the dimension by one. -/
theorem finrank_direction_inf_add_one [FiniteDimensional K V] {s t H : AffineSubspace K V}
    (hts : t ≤ s) (hHs : H ≤ s) (hH : finrank K H.direction + 1 = finrank K s.direction)
    (htH : ¬ t ≤ H) (hne : ((t ⊓ H : AffineSubspace K V) : Set V).Nonempty) :
    finrank K (t ⊓ H).direction + 1 = finrank K t.direction :=
  sorry

/-- The **restriction** `A^t = {t ∩ H ≠ ∅ : H ∈ A − A_t}` of `A` to a flat `t` of the ambient
flat (p. 324, (3.44)): an arrangement with ambient flat `t`. -/
noncomputable def restrict [FiniteDimensional K V] (t : AffineSubspace K V)
    (ht : (t : Set V).Nonempty) (htA : t ≤ A.ambient) : Arrangement K V := by
  classical exact
  { ambient := t
    hyperplanes := ((A.hyperplanes.filter fun H => ¬ t ≤ H).image (t ⊓ ·)).filter
      fun s => (s : Set V).Nonempty
    nonempty_ambient := ht
    le_ambient := by
      intro H hH
      obtain ⟨⟨H', -, rfl⟩, -⟩ := And.imp_left Finset.mem_image.1 (Finset.mem_filter.1 hH)
      exact inf_le_left
    nonempty_hyp := fun H hH => (Finset.mem_filter.1 hH).2
    finrank_hyp := by
      intro H hH
      obtain ⟨⟨H', hH', rfl⟩, hne⟩ := And.imp_left Finset.mem_image.1 (Finset.mem_filter.1 hH)
      obtain ⟨hH'A, htH'⟩ := Finset.mem_filter.1 hH'
      exact finrank_direction_inf_add_one htA (A.le_ambient H' hH'A) (A.finrank_hyp H' hH'A)
        htH' hne }

/-- `A` is in **general position** (p. 327): for every set `B` of `p` hyperplanes of `A`, if
`p ≤ n = dim(A)` then `⋂ B` is nonempty of dimension `n − p`, and if `p > n` then `⋂ B = ∅`. -/
def InGeneralPosition : Prop :=
  ∀ B ⊆ A.hyperplanes,
    (#B ≤ A.dim → A.IsCentralSubset B ∧ finrank K (A.meet B).direction = A.dim - #B) ∧
      (A.dim < #B → ¬ A.IsCentralSubset B)

end Arrangement

end Field

/-! ### Regions of a real arrangement (pp. 325-326) -/

namespace Arrangement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Arrangement ℝ V)

/-- The complement `X = V − ⋃_{H ∈ A} H` of the hyperplanes in the ambient flat. -/
def complement : Set V := (A.ambient : Set V) \ ⋃ H ∈ A.hyperplanes, (H : Set V)

/-- The set `R(A)` of **regions** of a real arrangement (p. 325): the connected components of
the complement `X`. -/
def regions : Set (Set V) := (fun x => connectedComponentIn A.complement x) '' A.complement

/-- The number `r(A) = #R(A)` of regions (p. 326). -/
noncomputable def numRegions : ℕ := A.regions.ncard

/-- A set `R` is **relatively bounded** for `A` (p. 326) if it lies within bounded distance of
the lineality space: `R ⊆ B + lineality(A)` for a bounded set `B` (for `ambient = ⊤` in an inner
product space this is the book's "`R ∩ W` is bounded", `W` the span of the normals). -/
def IsRelBounded (R : Set V) : Prop :=
  ∃ B : Set V, Bornology.IsBounded B ∧ R ⊆ B + (A.lineality : Set V)

/-- The number `b(A)` of relatively bounded regions (p. 326). -/
noncomputable def numRelBoundedRegions : ℕ := {R ∈ A.regions | A.IsRelBounded R}.ncard

end Arrangement

/-! ### Arrangements defined over `ℤ` (p. 328) -/

/-- An arrangement **defined over `ℤ`** (p. 328): hyperplanes `α_i · x = a_i` (`i ∈ ι`) with
`α_i ∈ ℤⁿ − 0` and `a_i ∈ ℤ`. Over a field `K` the same equations give the arrangement
`IntArrangement.toArrangement K` (the book's `A` over `ℚ`, and `A_q` over `F_q`). -/
structure IntArrangement (n : ℕ) (ι : Type*) [Fintype ι] where
  /-- The normals. -/
  α : ι → Fin n → ℤ
  /-- The right-hand sides. -/
  a : ι → ℤ
  α_ne : ∀ i, α i ≠ 0

namespace IntArrangement

variable {n : ℕ} {ι : Type*} [Fintype ι] (D : IntArrangement n ι) (K : Type*) [Field K]

/-- The linear functional `x ↦ ∑_j α_{ij} x_j` over `K`. -/
def functional (i : ι) : Module.Dual K (Fin n → K) :=
  ∑ j, (D.α i j : K) • LinearMap.proj j

/-- The `i`-th linear functional sends `x` to `∑_j α_{ij} x_j`. -/
theorem functional_apply (i : ι) (x : Fin n → K) :
    D.functional K i x = ∑ j, (D.α i j : K) * x j :=
  sorry

/-- The flat `{x ∈ Kⁿ : ∑_j α_{ij} x_j = a_i}` over `K`. -/
def hyperplaneOver (i : ι) : AffineSubspace K (Fin n → K) where
  carrier := {x | D.functional K i x = D.a i}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
      smul_eq_mul] at *
    rw [h₁, h₂, h₃]; ring

/-- The `i`-th hyperplane over `K` is nonempty when its coefficients are not all `0` in `K`. -/
theorem nonempty_hyperplaneOver (i : ι) (h : (fun j => (D.α i j : K)) ≠ 0) :
    ((D.hyperplaneOver K i : AffineSubspace K (Fin n → K)) : Set (Fin n → K)).Nonempty :=
  sorry

/-- The `i`-th hyperplane over `K` has codimension `1` when its coefficients are not all `0`. -/
theorem finrank_hyperplaneOver (i : ι) (h : (fun j => (D.α i j : K)) ≠ 0) :
    finrank K (D.hyperplaneOver K i).direction + 1 =
      finrank K (⊤ : AffineSubspace K (Fin n → K)).direction :=
  sorry

/-- The arrangement in `Kⁿ` given by the equations of `D` over a field `K` in which no normal
vanishes (the book's `A_q` for `K = F_q`). -/
noncomputable def toArrangement (h : ∀ i, (fun j => (D.α i j : K)) ≠ 0) :
    Arrangement K (Fin n → K) := by
  classical exact
  { ambient := ⊤
    hyperplanes := Finset.univ.image (D.hyperplaneOver K)
    nonempty_ambient := ⟨0, trivial⟩
    le_ambient := fun _ _ => le_top
    nonempty_hyp := by
      intro H hH
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hH
      exact D.nonempty_hyperplaneOver K i (h i)
    finrank_hyp := by
      intro H hH
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hH
      exact D.finrank_hyperplaneOver K i (h i) }

/-- Over a field of characteristic `0`, the coefficients of each hyperplane are not all `0`. -/
theorem cast_ne_zero [CharZero K] (i : ι) : (fun j => (D.α i j : K)) ≠ 0 :=
  sorry

/-- The arrangement of `D` over a field of characteristic zero (the book's `A` in `ℚⁿ`). -/
noncomputable def toArrangementOfCharZero [CharZero K] : Arrangement K (Fin n → K) :=
  D.toArrangement K (D.cast_ne_zero K)

/-- `D` has **good reduction** from `K` to `F` (p. 328): `L(A_K) ≅ L(A_F)`. -/
def HasGoodReduction (F : Type*) [Field F] (hK : ∀ i, (fun j => (D.α i j : K)) ≠ 0)
    (hF : ∀ i, (fun j => (D.α i j : F)) ≠ 0) : Prop :=
  Nonempty ((D.toArrangement K hK).L ≃o (D.toArrangement F hF).L)

end IntArrangement

/-! ### The Shi arrangement (p. 330) -/

/-- For `i < j`, the vector `e_i - e_j` of `ℤⁿ` is nonzero. -/
theorem single_sub_single_ne_zero {n : ℕ} {i j : Fin n} (hij : i < j) :
    (Pi.single i 1 - Pi.single j 1 : Fin n → ℤ) ≠ 0 :=
  sorry

/-- The **Shi arrangement** `S_n` (p. 330, Example 3.11.12): the hyperplanes `x_i − x_j = 0` and
`x_i − x_j = 1` for `1 ≤ i < j ≤ n`, indexed by pairs `i < j` and `c ∈ {0, 1}`. -/
def shi (n : ℕ) : IntArrangement n ({p : Fin n × Fin n // p.1 < p.2} × Fin 2) where
  α p := Pi.single p.1.1.1 1 - Pi.single p.1.1.2 1
  a p := (p.2 : ℤ)
  α_ne p := single_sub_single_ne_zero p.1.2

end HyperplaneArrangement

/-! ### Zeta units, natural labelings and R-labelings (Sections 3.12-3.14) -/

section IncidenceAlgebraLabelings

open IncidenceAlgebra

/-- The zeta function `ζ` as a unit of the incidence algebra `I(P)` (its inverse is `μ`), so
that `ζ ^ n` is defined for every `n ∈ ℤ`. -/
noncomputable def zetaUnit (α : Type*) [PartialOrder α] [DecidableEq α] [DecidableLE α]
    [LocallyFiniteOrder α] : (IncidenceAlgebra ℤ α)ˣ :=
  ⟨zeta ℤ, mu ℤ, zeta_mul_mu, mu_mul_zeta ℤ α⟩

variable {α : Type*} [PartialOrder α]

/-- A labeling `ω : P ≃ [p]` (0-based) is natural if `s < t` implies `ω(s) < ω(t)`. -/
def IsNaturalLabeling {p : ℕ} (ω : α ≃ Fin p) : Prop := StrictMono ω

/-- The label word `λ(t₀, t₁) λ(t₁, t₂) ⋯ λ(t_{ℓ-1}, t_ℓ)` of a chain `t₀, t₁, …, t_ℓ` under an
edge labeling `λ`. An edge labeling of the Hasse diagram `H(P) = {(s, t) : s ⋖ t}` is modelled
as a function `lab : α → α → ℤ`, of which only the values on covers `s ⋖ t` are ever read. -/
def labelWord (lab : α → α → ℤ) (l : List α) : List ℤ := List.zipWith lab l l.tail

/-- Definition 3.14.1: an edge labeling `λ` is an R-labeling if every interval `[s, t]` has a
unique saturated chain `s = t₀ ⋖ t₁ ⋖ ⋯ ⋖ t_ℓ = t` with
`λ(t₀, t₁) ≤ λ(t₁, t₂) ≤ ⋯ ≤ λ(t_{ℓ-1}, t_ℓ)`. -/
def IsRLabeling (lab : α → α → ℤ) : Prop :=
  ∀ s t : α, s ≤ t → ∃! l : List α, l.head? = some s ∧ l.getLast? = some t ∧
    l.IsChain (· ⋖ ·) ∧ (labelWord lab l).IsChain (· ≤ ·)

variable (α) in
/-- An R-poset is a poset with an R-labeling (Definition 3.14.1). -/
def IsRPoset : Prop := ∃ lab : α → α → ℤ, IsRLabeling lab

end IncidenceAlgebraLabelings

/-! ### The R-labeling of `J(P)` (Section 3.14) -/

section PosetLowerSetLabel

open Finset

section RLabelings

variable {α : Type*} [PartialOrder α]

open Classical in
/-- The edge labeling of `J(P)` of Example 3.14.3, for a labeling `ω : P ≃ [p]` (0-based):
`λ(I, I') = ∑_{t ∈ I' - I} ω(t)`. On a cover `I ⋖ I'` the set `I' - I` is a single element `t`,
so `λ(I, I') = ω(t)`, the label of the unique element of `I' - I`. -/
noncomputable def lowerSetLabel {p : ℕ} (ω : α ≃ Fin p) (I I' : LowerSet α) : ℤ :=
  ∑ j : Fin p with ω.symm j ∈ I' ∧ ω.symm j ∉ I, (j : ℤ)

end RLabelings

end PosetLowerSetLabel

/-! ### (P,ω)-partitions (Section 3.15) -/

section PPartition

open Finset Polynomial Order

variable {α : Type*} [PartialOrder α] {p : ℕ}

/-! ### (P,ω)-partitions and their multivariate generating function -/

/-- Definition 3.15.1: `σ : P → ℕ` is a `(P,ω)`-partition if `s ≤ t ⇒ σ(s) ≥ σ(t)`, and
`s < t`, `ω(s) > ω(t) ⇒ σ(s) > σ(t)`. -/
def IsPOmegaPartition (ω : α ≃ Fin p) (σ : α → ℕ) : Prop :=
  Antitone σ ∧ ∀ s t, s < t → ω t < ω s → σ t < σ s

/-- `F_{P,ω} = ∑_σ ∏_t x_t^{σ(t)}`, the sum over all `(P,ω)`-partitions, the variables indexed by
the elements of `P`. -/
noncomputable def pOmegaGF (ω : α ≃ Fin p) : MvPowerSeries α ℤ :=
  fun d => by classical exact if IsPOmegaPartition ω ⇑d then 1 else 0

/-- `S_w`: the maps `σ : P → ℕ` with `σ' = σ ∘ ω⁻¹ : [p] → ℕ` compatible with `w`. -/
def compatSet (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) : Set (α → ℕ) :=
  {σ | IsCompatible w (σ ∘ ω.symm)}

/-- (3.58): `F_w = ∑_{σ ∈ S_w} ∏_t x_t^{σ(t)}`. -/
noncomputable def compatGF (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) : MvPowerSeries α ℤ :=
  fun d => if IsCompatible w (⇑d ∘ ω.symm) then 1 else 0

/-- The monomial `x_{w'_1} ⋯ x_{w'_j}`, where `w'_i = j` iff `w_i = ω(t_j)`: the variable
`x_{w'_i}` is `X (ω.symm (w i))`. -/
noncomputable def prefixMonomial (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) (j : ℕ) :
    MvPolynomial α ℤ :=
  ∏ k ∈ univ.filter (fun k : Fin p => k.val < j), MvPolynomial.X (ω.symm (w k))

/-- The numerator `∏_{j ∈ D(w)} x_{w'_1} ⋯ x_{w'_j}` of (3.59). -/
noncomputable def compatNum (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) : MvPolynomial α ℤ :=
  ∏ j ∈ descentSet ⇑w, prefixMonomial ω w j

/-- The denominator `∏_{i=1}^p (1 - x_{w'_1} ⋯ x_{w'_i})` of (3.59). -/
noncomputable def compatDen (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) : MvPolynomial α ℤ :=
  ∏ i ∈ Icc 1 p, (1 - prefixMonomial ω w i)

/-! ### Specializations -/

variable [Fintype α] [DecidableEq α] [DecidableLE α]

/-- `a(n)`, the number of `(P,ω)`-partitions of `n`. -/
noncomputable def pOmegaCount (ω : α ≃ Fin p) (n : ℕ) : ℕ :=
  {σ : α → ℕ | IsPOmegaPartition ω σ ∧ ∑ t, σ t = n}.ncard

/-- (3.62): `G_{P,ω}(x) = ∑_{n ≥ 0} a(n) x^n`. -/
noncomputable def pOmegaSeries (ω : α ≃ Fin p) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (pOmegaCount ω n : ℤ)

/-- (3.64): `W_{P,ω}(x) = ∑_{w ∈ L(P,ω)} x^{maj(w)}`. -/
noncomputable def pOmegaMajPoly (ω : α ≃ Fin p) : ℤ[X] :=
  ∑ w ∈ jordanHolderSet ω, X ^ maj ⇑w

/-- `Ω_{P,ω}(m)`: the number of `(P,ω)`-partitions `σ : P → [m]`. -/
noncomputable def pOmegaOrderCount (ω : α ≃ Fin p) (m : ℕ) : ℕ := by
  classical exact
    #((Fintype.piFinset fun _ : α => Icc 1 m).filter fun σ => IsPOmegaPartition ω σ)

/-- `e_{P,ω}(s)`: the number of surjective `(P,ω)`-partitions `σ : P → [s]`. -/
noncomputable def pOmegaSurjCount (ω : α ≃ Fin p) (s : ℕ) : ℕ := by
  classical exact
    #((Fintype.piFinset fun _ : α => Icc 1 s).filter fun σ =>
      IsPOmegaPartition ω σ ∧ ∀ i ∈ Icc 1 s, ∃ t, σ t = i)

/-- The `(P,ω)`-order polynomial `Ω_{P,ω} = ∑_{s=0}^{p} e_{P,ω}(s) (X choose s)`. -/
noncomputable def pOmegaOrderPoly (ω : α ≃ Fin p) : ℚ[X] :=
  ∑ s ∈ range (p + 1), C ((pOmegaSurjCount ω s : ℚ) / s.factorial) * descPochhammer ℚ s

/-- `H_{P,ω}(x) = ∑_{m ≥ 0} Ω_{P,ω}(m) x^m`. -/
noncomputable def pOmegaOrderSeries (ω : α ≃ Fin p) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (pOmegaOrderCount ω m : ℤ)

/-- The `(P,ω)`-Eulerian polynomial `A_{P,ω}(x) = ∑_{w ∈ L(P,ω)} x^{1 + des(w)}`. -/
noncomputable def pOmegaEulerianPoly (ω : α ≃ Fin p) : ℤ[X] :=
  ∑ w ∈ jordanHolderSet ω, X ^ (1 + des ⇑w)

omit [Fintype α] [DecidableEq α] [DecidableLE α]

/-! ### Reciprocity -/

/-- The complementary labeling `ω̄(t) = p + 1 - ω(t)` (0-based: `p - 1 - ω t`). -/
def complLabeling (ω : α ≃ Fin p) : α ≃ Fin p := ω.trans Fin.revPerm

/-- `w̄ = (p + 1 - w_1) ⋯ (p + 1 - w_p)`. -/
def complPerm (w : Equiv.Perm (Fin p)) : Equiv.Perm (Fin p) := w.trans Fin.revPerm

/-- The field of rational functions in the variables `x_t`, `t ∈ P`. -/
abbrev MvRatFunc (α : Type*) := FractionRing (MvPolynomial α ℤ)

/-- `(N, D)` presents the power series `F` as the rational function `N / D`: `D` has constant
term `1` (so it is invertible in power series) and `F · D = N`. -/
def IsPresentation (F : MvPowerSeries α ℤ) (N D : MvPolynomial α ℤ) : Prop :=
  MvPolynomial.constantCoeff D = 1 ∧ F * (D : MvPowerSeries α ℤ) = N

/-- The substitution `x_t ↦ 1 / x_t`, from polynomials to rational functions: a rational function
`r = N / D` becomes `r(1/x) = invVars N / invVars D`. -/
noncomputable def invVars : MvPolynomial α ℤ →ₐ[ℤ] MvRatFunc α :=
  MvPolynomial.aeval fun t => (algebraMap (MvPolynomial α ℤ) (MvRatFunc α) (MvPolynomial.X t))⁻¹

/-! ### Natural labelings -/

/-- `δ(t)`: the length of the longest chain `t = t_0 < t_1 < ⋯ < t_ℓ` with first element `t`. -/
noncomputable def chainDepth (t : α) : ℕ := (coheight t).toNat

/-- `δ(P) = ∑_{t ∈ P} δ(t)`. -/
noncomputable def totalChainDepth (α : Type*) [PartialOrder α] [Fintype α] : ℕ :=
  ∑ t : α, chainDepth t

/-- The `δ`-chain condition: for every `t ∈ P`, all maximal chains of `V_t = {u ∈ P : u ≥ t}`
have the same length. -/
def DeltaChainCondition (α : Type*) [PartialOrder α] : Prop :=
  ∀ t : α, ∃ n, IsGradedOfRank (Set.Ici t) n

/-- The `λ`-chain condition: every element of `P` lies in a chain of maximum length `ℓ(P)`. -/
def LambdaChainCondition (α : Type*) [PartialOrder α] : Prop :=
  ∀ t : α, ∃ C : Set α, IsChain (· ≤ ·) C ∧ t ∈ C ∧ C.encard = posetLength α + 1

/-- `A_m(P)`: the order-reversing maps `σ : P → [m]`. -/
noncomputable def orderRevMaps (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    (m : ℕ) : Finset (α → ℕ) := by
  classical exact (Fintype.piFinset fun _ : α => Icc 1 m).filter Antitone

/-- `Ā_m(P)`: the strict order-reversing maps `σ : P → [m]`. -/
noncomputable def strictOrderRevMaps (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    (m : ℕ) : Finset (α → ℕ) := by
  classical exact (Fintype.piFinset fun _ : α => Icc 1 m).filter StrictAnti

end PPartition

/-! ### Eulerian posets and the cd-index (Sections 3.16-3.17) -/

section PosetEulerian

open Finset Polynomial

/-! ### Simplicial posets (Section 3.16, p. 353) -/

section Simplicial

variable (α : Type*) [PartialOrder α] [OrderBot α]

/-- A poset with `0̂` is *simplicial* if every interval `[0̂,t]` is a boolean algebra
(`B_k` is modelled as `Finset (Fin k)`). -/
def IsSimplicial : Prop :=
  ∀ t : α, ∃ k : ℕ, Nonempty (Set.Iic t ≃o Finset (Fin k))

/-- `W_i`, the number of `t ∈ P` with `[0̂,t] ≅ B_i`. -/
noncomputable def numBooleanBelow [Fintype α] (i : ℕ) : ℕ := by
  classical exact #{t : α | Nonempty (Set.Iic t ≃o Finset (Fin i))}

end Simplicial

/-! ### The toric `h`- and `g`-polynomials (Section 3.16, (3.74)-(3.76)) -/

section Toric

variable (α : Type*) [PartialOrder α] [OrderBot α] [Fintype α] [DecidableEq α]
  [LocallyFiniteOrder α]

/-- The pair `(f([0̂,t],x), g([0̂,t],x))` of (3.74)-(3.76), by well-founded recursion on `t`
(the interval `[0̂,t]` of `P̃` is identified with `t`): `f = g = 1` at `t = 0̂`; otherwise, with
`ρ(t) = n + 1`, `f = ∑_{s < t} g(s) (x - 1)^{n - ρ(s)}` and
`g = h₀ + (h₁ - h₀) x + ⋯ + (h_m - h_{m-1}) x^m`, `m = ⌊n/2⌋`, where `f = ∑ hᵢ xⁱ`; the
coefficient `hᵢ - h_{i-1}` is the `i`-th coefficient of `(1 - x) f`. -/
noncomputable def toricFG : α → ℤ[X] × ℤ[X] :=
  haveI : WellFoundedLT α := Finite.to_wellFoundedLT
  WellFounded.fix (wellFounded_lt (α := α)) fun t rec =>
    if t = ⊥ then (1, 1) else
      let f : ℤ[X] := ∑ s ∈ (Finset.Iio t).attach,
        (rec s.1 (Finset.mem_Iio.1 s.2)).2 * (X - 1) ^ (posetRank t - 1 - posetRank s.1)
      (f, ∑ i ∈ range ((posetRank t - 1) / 2 + 1), C (((1 - X) * f).coeff i) * X ^ i)

/-- The toric `h`-polynomial `f([0̂,t],x)` of (3.74), (3.76); `f(P,x)` is `toricF α ⊤`. -/
noncomputable def toricF (t : α) : ℤ[X] := (toricFG α t).1

end Toric

/-! ### The `ab`-index (Section 3.17, p. 359) -/

section ABIndex

variable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]
  [BoundedOrder α]

/-- The `ab`-index `Ψ_P(a,b) = ∑_{S ⊆ [n-1]} β_P(S) u_S` of a poset with `0̂, 1̂` of rank
`n = ρ(1̂)`, with Chapter 1's characteristic monomials `u_S`. -/
noncomputable def posetABIndex : FreeAlgebra ℤ ABLetter :=
  ∑ S ∈ (Icc 1 (posetRank (⊤ : α) - 1)).powerset,
    flagH α S • charMonomial (posetRank (⊤ : α)) S

end ABIndex

/-! ### Spans of flag `h`-vectors of Eulerian posets (Section 3.17, p. 362) -/

section FlagSpan

/-- The flag `h`-vectors `β_P : 2^{[n-1]} → ℝ` of the Eulerian posets `P` of rank `n`. -/
def eulerianFlagH (n : ℕ) : Set (↥(Icc 1 (n - 1)).powerset → ℝ) :=
  {v | ∃ (β : Type) (_ : PartialOrder β) (_ : Fintype β) (_ : DecidableEq β)
    (_ : DecidableLE β) (_ : LocallyFiniteOrder β) (_ : BoundedOrder β),
    IsEulerian β ∧ IsGradedOfRank β n ∧ v = fun S => (flagH β S.1 : ℝ)}

/-- `𝓕_n`, the linear span of the flag `h`-vectors of the Eulerian posets of rank `n`. -/
noncomputable def flagHSpan (n : ℕ) : Submodule ℝ (↥(Icc 1 (n - 1)).powerset → ℝ) :=
  Submodule.span ℝ (eulerianFlagH n)

/-- `𝓖_n`, the affine span of the flag `h`-vectors of the Eulerian posets of rank `n`. -/
noncomputable def flagHAffineSpan (n : ℕ) : AffineSubspace ℝ (↥(Icc 1 (n - 1)).powerset → ℝ) :=
  affineSpan ℝ (eulerianFlagH n)

end FlagSpan

end PosetEulerian

/-! ### Binomial posets and rank-selected intervals (Sections 3.18-3.19) -/

section IncidenceAlgebraBinomial

open Finset PowerSeries

/-! ### Binomial posets (Section 3.18) -/

section Binomial

variable (α : Type*) [PartialOrder α]

/-- Definition 3.18.2: `P` is a binomial poset with factorial function `B`: `P` is locally
finite (the instance argument) with a `0̂` (the `OrderBot` instance) and contains an infinite
chain; every interval `[s,t]` is graded, of rank `ℓ(s,t)`; and every interval of length `n` has
exactly `B(n)` maximal chains. -/
structure IsBinomialPoset [LocallyFiniteOrder α] [OrderBot α] (B : ℕ → ℕ) : Prop where
  exists_infinite_chain : ∃ C : Set α, IsChain (· ≤ ·) C ∧ C.Infinite
  isGradedOfRank_Icc : ∀ s t : α, s ≤ t → IsGradedOfRank (Set.Icc s t) (intervalLength s t)
  numMaxChains_Icc : ∀ s t : α, s ≤ t → numMaxChains (Set.Icc s t) = B (intervalLength s t)

/-- The series `∑_{n ≥ 0} xⁿ / B(n)` attached to a factorial function `B`
(the image of `ζ` in Example 3.18.6). -/
noncomputable def factorialSeries (K : Type*) [Field K] (B : ℕ → ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun n => ((B n : K))⁻¹

/-- Example 3.18.3(c): `B(q)`, the finite-dimensional subspaces of an infinite-dimensional
vector space over `F` (here `ℕ →₀ F`), ordered by inclusion. -/
def FinDimSubspace (F : Type*) [Field F] : Type _ :=
  {W : Submodule F (ℕ →₀ F) // FiniteDimensional F W}

namespace FinDimSubspace

variable (F : Type*) [Field F]

instance : PartialOrder (FinDimSubspace F) :=
  inferInstanceAs (PartialOrder {W : Submodule F (ℕ →₀ F) // FiniteDimensional F W})

noncomputable instance : OrderBot (FinDimSubspace F) where
  bot := ⟨⊥, inferInstance⟩
  bot_le W := show (⊥ : Submodule F (ℕ →₀ F)) ≤ W.1 from bot_le

/-- Over a finite field every interval of `B(q)` is finite. -/
theorem finite_Icc [Finite F] (a b : FinDimSubspace F) : (Set.Icc a b).Finite :=
  sorry

noncomputable instance [Finite F] : LocallyFiniteOrder (FinDimSubspace F) :=
  LocallyFiniteOrder.ofFiniteIcc (finite_Icc F)

end FinDimSubspace

variable [OrderBot α]

/-- Example 3.18.3(f): the Veronese subposet `P^{(k)} = {t ∈ P : k ∣ ℓ(0̂,t)}`, with the
induced order. -/
def Veronese (k : ℕ) : Type _ := {t : α // k ∣ intervalLength ⊥ t}

namespace Veronese

variable {α} (k : ℕ)

instance : PartialOrder (Veronese α k) :=
  inferInstanceAs (PartialOrder {t : α // k ∣ intervalLength ⊥ t})

open Classical in
noncomputable instance [LocallyFiniteOrder α] : LocallyFiniteOrder (Veronese α k) :=
  inferInstanceAs (LocallyFiniteOrder {t : α // k ∣ intervalLength ⊥ t})

/-- The interval `[⊥, ⊥]` has length `0`. -/
theorem intervalLength_bot_bot : intervalLength (⊥ : α) ⊥ = 0 :=
  sorry

instance : OrderBot (Veronese α k) where
  bot := ⟨⊥, by rw [intervalLength_bot_bot]; exact dvd_zero k⟩
  bot_le t := show (⊥ : α) ≤ t.1 from bot_le

end Veronese

end Binomial

/-! ### The reduced incidence algebra (Section 3.18) -/

section Reduced

variable (K : Type*) [Field K] {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

/-- p. 367: `f ∈ I(P)` lies in `R(P)`: `f(s,t) = f(s',t')` whenever `ℓ(s,t) = ℓ(s',t')`. -/
def IsReducedIncidence (f : IncidenceAlgebra K α) : Prop :=
  ∀ s t s' t' : α, s ≤ t → s' ≤ t' → intervalLength s t = intervalLength s' t' →
    f s t = f s' t'

variable (α) [DecidableEq α]

/-- The reduced incidence algebra `R(P)`: the subalgebra of `I(P)` generated by the reduced
incidence functions. By Theorem 3.18.4(a) its elements are exactly the reduced incidence
functions when `P` is binomial. -/
noncomputable def reducedIncidenceAlgebra : Subalgebra K (IncidenceAlgebra K α) :=
  Algebra.adjoin K {f | IsReducedIncidence K f}

end Reduced

/-! ### Rank-selected intervals (Section 3.19) -/

section RankSelected

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

open Classical in
/-- (3.93): the rank-selected interval `[s,t]_S = {u ∈ [s,t] : u = s, u = t, or ℓ(s,u) ∈ S}`. -/
noncomputable def rankSelectedInterval (S : Set ℕ) (s t : α) : Finset α :=
  (Icc s t).filter fun u => u = s ∨ u = t ∨ intervalLength s u ∈ S

/-- For `s ≤ t`, the bottom element `s` lies in the rank-selected interval `[s,t]_S`. -/
theorem left_mem_rankSelectedInterval (S : Set ℕ) {s t : α} (h : s ≤ t) :
    s ∈ rankSelectedInterval S s t :=
  sorry

/-- For `s ≤ t`, the top element `t` lies in the rank-selected interval `[s,t]_S`. -/
theorem right_mem_rankSelectedInterval (S : Set ℕ) {s t : α} (h : s ≤ t) :
    t ∈ rankSelectedInterval S s t :=
  sorry

variable (K : Type*) [Ring K]

open Classical in
/-- p. 371: `μ_S(s,t)`, the Möbius function of the subposet `[s,t]_S` evaluated at `(s,t)`
(`0` when `s ≰ t`). -/
noncomputable def rankSelectedMu (S : Set ℕ) (s t : α) : K :=
  if h : s ≤ t then
    IncidenceAlgebra.mu K (α := ↥(rankSelectedInterval S s t))
      ⟨s, left_mem_rankSelectedInterval S h⟩ ⟨t, right_mem_rankSelectedInterval S h⟩
  else 0

end RankSelected

/-- Proposition 3.19.4: `f_{n,k}(q) = ∑ q^{inv(w)}`, the sum over the permutations `w` of `[n]`
with descent set `D(w) = {i ∈ [n-1] : k ∣ i}`. -/
noncomputable def periodicDescentInvPoly (n k : ℕ) : Polynomial ℤ :=
  ∑ w ∈ (univ : Finset (Equiv.Perm (Fin n))).filter
      (fun w : Equiv.Perm (Fin n) => descentSet ⇑w = (Icc 1 (n - 1)).filter (k ∣ ·)),
    Polynomial.X ^ numInversions ⇑w

end IncidenceAlgebraBinomial

/-! ### Promotion and evacuation (Section 3.20) -/

section PosetPromotion

section Labels

variable {α : Type*}

/-- The label function `t ↦ f(t)` of a labelling `f : α ≃ Fin n`, with values in `ℕ`. -/
def labelFn {n : ℕ} (f : α ≃ Fin n) : α → ℕ := fun x => f x

variable [Fintype α]

/-- The dual labelling `f*(t) = p + 1 - f(t)` on the dual poset `P*`, for labels `0, …, p - 1`:
`g*(t) = p - 1 - g(t)`, where `p = #P`. -/
def dualLabel (g : α → ℕ) : αᵒᵈ → ℕ := fun x => Fintype.card α - 1 - g (OrderDual.ofDual x)

end Labels

section Promotion

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

open Classical in
/-- One sliding step of promotion inside the region `S`: among the elements of `S` covering `t`
in the subposet `S`, the one with the smallest label `g`, or `none` if `t` is maximal in `S`. -/
noncomputable def slideNext (S : Finset α) (g : α → ℕ) (t : α) : Option α :=
  if h : (S.filter fun u => t < u ∧ ∀ w ∈ S, ¬ (t < w ∧ w < u)).Nonempty then
    some (Classical.choose (Finset.exists_min_image _ g h))
  else none

/-- The promotion chain in the region `S` starting at `t`: `t = t₁ ⋖ t₂ ⋖ ⋯ ⋖ t_k`, each
`t_{i+1} = slideNext S g t_i`, stopping at a maximal element of `S` (with `n` steps of fuel). -/
noncomputable def promotionChain (S : Finset α) (g : α → ℕ) : ℕ → α → List α
  | 0, t => [t]
  | n + 1, t =>
    match slideNext S g t with
    | none => [t]
    | some u => t :: promotionChain S g n u

open Classical in
/-- Promotion of the labels `g` on the region `S` (the labels outside `S` are frozen): remove
the smallest label at `t₁`, slide labels down the promotion chain `t₁ ⋖ ⋯ ⋖ t_k` of `S`, give
`t_k` the label `#S + 1` (`#S` in `0`-based labels), and subtract `1` from every label of `S`. -/
noncomputable def promoteOn (S : Finset α) (g : α → ℕ) : α → ℕ :=
  if h : S.Nonempty then
    fun x =>
      if x ∈ S then
        if x ∈ promotionChain S g S.card (Classical.choose (S.exists_min_image g h)) then
          match slideNext S g x with
          | some u => g u - 1
          | none => S.card - 1
        else g x - 1
      else g x
  else g

/-- The promotion `f∂` of a linear extension, on its label function `g`: promotion on all of
`P`. -/
noncomputable def promotion (g : α → ℕ) : α → ℕ := promoteOn Finset.univ g

/-- Evacuation on the region `S` with `n` steps: promote on `S`, freeze the largest label
`#S - 1` (`0`-based), and continue on the elements of `S` with smaller labels. -/
noncomputable def evacuateOn : ℕ → Finset α → (α → ℕ) → (α → ℕ)
  | 0, _, g => g
  | n + 1, S, g => evacuateOn n (S.filter fun x => promoteOn S g x + 1 < S.card) (promoteOn S g)

/-- The evacuation `fε` of a linear extension, on its label function `g`: apply `∂`, freeze the
label `p`, apply `∂` to the elements labelled `1, …, p - 1`, freeze `p - 1`, and so on until
every label is frozen. -/
noncomputable def evacuation (g : α → ℕ) : α → ℕ := evacuateOn (Fintype.card α) Finset.univ g

/-- The dual evacuation `fε* = (f*ε)*`, with `ε` computed in the dual poset `P*`. -/
noncomputable def dualEvacuation (g : α → ℕ) : α → ℕ :=
  fun x => Fintype.card α - 1 - evacuation (dualLabel g) (OrderDual.toDual x)

end Promotion

section Words

/-- The relations (3.101) on a family `τ_0, τ_1, …` in a monoid: `τ_i² = 1`, and `τ_i τ_j =
τ_j τ_i` whenever `|i - j| > 1`. -/
def IsTauFamily {H : Type*} [Monoid H] (τ : ℕ → H) : Prop :=
  (∀ i, τ i * τ i = 1) ∧ ∀ i j, i + 1 < j → τ i * τ j = τ j * τ i

/-- The word `δ_j = τ₁ τ₂ ⋯ τ_j`, as its list of indices `[1, 2, …, j]`. -/
def deltaWord (j : ℕ) : List ℕ := List.range' 1 j

/-- The word `γ_j = δ_j δ_{j-1} ⋯ δ₁`, as a list of indices. -/
def gammaWord (j : ℕ) : List ℕ := ((List.range j).reverse.map fun i => deltaWord (i + 1)).flatten

/-- The word `γ*_j = (τ_j ⋯ τ₁)(τ_j ⋯ τ₂) ⋯ (τ_j τ_{j-1})(τ_j)`, as a list of indices. -/
def gammaStarWord (j : ℕ) : List ℕ :=
  ((List.range j).map fun k => (List.range' (k + 1) (j - k)).reverse).flatten

end Words

end PosetPromotion

/-! ### Differential posets (Section 3.21) -/

section PosetDifferential

open Finset

section Differential

variable (α : Type*) [PartialOrder α]

/-- Definition 3.21.1: `P` is `r`-differential. Axiom (D1) is the instance arguments (`0̂`,
locally finite) together with `isGraded`; (D2) is `card_up` and (D3) is `card_common`. The
counts are `Set.encard`s, so "exactly `k`" is read literally. -/
structure IsDifferential [OrderBot α] [LocallyFiniteOrder α] (r : ℕ) : Prop where
  pos : 0 < r
  isGraded : IsGraded α
  card_up : ∀ t : α, {u | t ⋖ u}.encard = {s | s ⋖ t}.encard + r
  card_common : ∀ s t : α, s ≠ t →
    {u | u ⋖ s ∧ u ⋖ t}.encard = {u | s ⋖ u ∧ t ⋖ u}.encard

/-- The level `P_n` of the elements of rank `n` (p. 382); `p_n` is `(rankLevel α n).ncard`. -/
def rankLevel (n : ℕ) : Set α := {t | posetRank t = n}

end Differential

section Operators

variable (K : Type*) [CommRing K] (α : Type*) [PartialOrder α]

open Classical in
/-- The up operator `U` on `K̂P = α → K` (p. 381): `U s = ∑_{t ⋗ s} t`, extended continuously,
so the coefficient of `t` in `U f` is `∑_{s ⋖ t} f s` (taken to be `0` if `t` covers infinitely
many elements, which never happens under (D1)). -/
noncomputable def upOp : Module.End K (α → K) :=
  LinearMap.pi fun t =>
    if h : {s : α | s ⋖ t}.Finite then ∑ s ∈ h.toFinset, LinearMap.proj s else 0

open Classical in
/-- The down operator `D` on `K̂P = α → K` (p. 381): `D s = ∑_{t ⋖ s} t`, extended continuously,
so the coefficient of `t` in `D f` is `∑_{u ⋗ t} f u` (taken to be `0` if `t` is covered by
infinitely many elements). -/
noncomputable def downOp : Module.End K (α → K) :=
  LinearMap.pi fun t =>
    if h : {u : α | t ⋖ u}.Finite then ∑ u ∈ h.toFinset, LinearMap.proj u else 0

end Operators

section Counts

variable (α : Type*) [PartialOrder α] [OrderBot α]

/-- `e(t)`, the number of saturated chains `0̂ = t₀ ⋖ t₁ ⋖ ⋯ ⋖ tₙ = t`, `n = ρ(t)`
(Example 3.21.5). -/
noncomputable def numSatChains (t : α) : ℕ :=
  Nat.card {c : Fin (posetRank t + 1) → α //
    c 0 = ⊥ ∧ c (Fin.last _) = t ∧ ∀ i : Fin (posetRank t), c i.castSucc ⋖ c i.succ}

/-- `κ_ℓ`, the number of Hasse walks of length `ℓ` from `0̂` to `0̂` (p. 384). -/
noncomputable def numClosedHasseWalks (ℓ : ℕ) : ℕ :=
  Nat.card {w : (SimpleGraph.hasse α).Walk ⊥ ⊥ // w.length = ℓ}

/-- `α(0 → n) = ∑_{t ∈ P_n} e(t)` (p. 386). -/
noncomputable def alphaZero (n : ℕ) : ℕ := ∑ᶠ t ∈ rankLevel α n, numSatChains α t

/-- `δ_n`, the number of Hasse walks of length `n` from `0̂`, with any ending element (p. 386). -/
noncomputable def numHasseWalksFromBot (n : ℕ) : ℕ :=
  Nat.card (Σ t : α, {w : (SimpleGraph.hasse α).Walk ⊥ t // w.length = n})

end Counts

/-- `α(n → n + k)`, the number of chains `tₙ ⋖ tₙ₊₁ ⋖ ⋯ ⋖ tₙ₊ₖ` with `ρ(tₙ) = n` (p. 386);
`α(n → n) = #Pₙ`. -/
noncomputable def upChainCount (α : Type*) [PartialOrder α] (n k : ℕ) : ℕ :=
  Nat.card {c : Fin (k + 1) → α // posetRank (c 0) = n ∧ ∀ i : Fin k, c i.castSucc ⋖ c i.succ}

section Exp

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- `e^{ax} = ∑_{n ≥ 0} aⁿ xⁿ / n!` for `a` in a (possibly noncommutative) `ℚ`-algebra `A`,
as an element of `A⟦x⟧` (p. 383). -/
noncomputable def expSeries (a : A) : PowerSeries A :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • a ^ n

/-- The action of a power series `F = ∑ Fₙ xⁿ` with operator coefficients on a vector `v ∈ K̂P`:
the vector of power series `t ↦ ∑ₙ (Fₙ v)(t) xⁿ` (p. 383, "the action of `f(U)` on `K̂P` is
well-defined"). -/
noncomputable def seriesAction {K α : Type*} [CommRing K] (F : PowerSeries (Module.End K (α → K)))
    (v : α → K) : α → PowerSeries K :=
  fun t => PowerSeries.mk fun n => (PowerSeries.coeff n F v) t

end Exp

section Levels

variable (K : Type*) [CommRing K] (α : Type*) [PartialOrder α]

/-- `P_{j-1,j}`: the Hasse diagram of `P` restricted to `P_{j-1} ∪ P_j`, an undirected bipartite
graph (p. 388); its adjacency matrix is `(twoLevelHasse α j).adjMatrix ℂ`. -/
def twoLevelHasse (j : ℕ) : SimpleGraph ↥(rankLevel α (j - 1) ∪ rankLevel α j) :=
  (SimpleGraph.hasse α).induce (rankLevel α (j - 1) ∪ rankLevel α j)

end Levels

end PosetDifferential

/-! ### Young's lattice (Section 3.21) -/

section PosetYoung

/-- Young's lattice is locally finite: the diagrams between `μ` and `ν` have their cells among
the subsets of the cells of `ν`. -/
noncomputable instance instLocallyFiniteOrderYoungDiagram :
    LocallyFiniteOrder YoungDiagram :=
  LocallyFiniteOrder.ofFiniteIcc fun μ ν => by
    classical
    refine ((ν.cells.powerset : Set (Finset (ℕ × ℕ))).toFinite.preimage
      (fun a _ b _ h => YoungDiagram.ext h)).subset ?_
    intro κ h
    simpa using h.2

end PosetYoung

/-! ## Chapter 4 -/

section RationalSeriesBasic

open Finset Polynomial

/-! ### Rational power series (Sections 4.1-4.2) -/

section RationalSeries

/-- A power series `F ∈ K[[x]]` is rational if `F = P(x) Q(x)⁻¹` for polynomials `P, Q` with
`Q(0) ≠ 0`, written with the denominator cleared (p. 535). -/
def IsRationalSeries {K : Type*} [Field K] (F : PowerSeries K) : Prop :=
  ∃ P Q : K[X], Q.coeff 0 ≠ 0 ∧ F * (Q : PowerSeries K) = (P : PowerSeries K)

/-- The Hadamard product `F ∗ G = ∑ f(n) g(n) xⁿ` of `F = ∑ f(n) xⁿ` and `G = ∑ g(n) xⁿ`
(p. 542). -/
noncomputable def hadamardProd {R : Type*} [Semiring R] (F G : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff n F * PowerSeries.coeff n G

end RationalSeries

/-! ### Quasipolynomials (Section 4.4) -/

section Quasipolynomials

variable {K : Type*}

/-- `f : ℕ → K` is a quasipolynomial of quasiperiod `N > 0`: there are polynomials
`f₀, …, f_{N-1}` with `f(n) = fᵢ(n)` whenever `n ≡ i (mod N)` (p. 546). The constituent of the
residue class `i` is `p i`. -/
def IsQuasipolynomial [Semiring K] (N : ℕ) (f : ℕ → K) : Prop :=
  0 < N ∧ ∃ p : ℕ → K[X], ∀ n : ℕ, f n = (p (n % N)).eval (n : K)

/-- `f : ℤ → K` is a quasipolynomial of quasiperiod `N > 0` (p. 546, the domain `ℤ`). -/
def IsQuasipolynomialInt [Ring K] (N : ℕ) (f : ℤ → K) : Prop :=
  0 < N ∧ ∃ p : ℕ → K[X], ∀ n : ℤ, f n = (p (n % (N : ℤ)).toNat).eval (n : K)

end Quasipolynomials

/-! ### Linear homogeneous diophantine equations (Section 4.5) -/

section Diophantine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The monoid `E_Φ = {α ∈ ℕ^ι : Φα = 0}` of `ℕ`-solutions of the system (4.10) given by an
integer matrix `Φ` (p. 548). -/
def solMonoid (Φ : Matrix κ ι ℤ) : AddSubmonoid (ι → ℕ) where
  carrier := {α | Φ.mulVec (fun i => (α i : ℤ)) = 0}
  zero_mem' := by
    change Φ.mulVec (fun _ => ((0 : ℕ) : ℤ)) = 0
    exact Matrix.mulVec_zero Φ
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    have : (fun i => ((a + b) i : ℤ)) = (fun i => (a i : ℤ)) + fun i => (b i : ℤ) := by
      ext i
      simp
    rw [this, Matrix.mulVec_add, ha, hb, add_zero]

/-- The positive solutions `Ē = E_Φ ∩ ℙ^ι` (p. 548). -/
def posSolSet (Φ : Matrix κ ι ℤ) : Set (ι → ℕ) := {α | α ∈ solMonoid Φ ∧ ∀ i, 0 < α i}

/-- The monoid `E_Φ` is positive: the system has a solution in `ℙ^ι` (p. 548). -/
def IsPositiveMonoid (Φ : Matrix κ ι ℤ) : Prop := (posSolSet Φ).Nonempty

/-- The generating function `G(x) = ∑_{α ∈ G} x^α` of a set `G ⊆ ℕ^ι`, so that `E(x)` and `Ē(x)`
of (4.11) and (4.12) are `setGF (solMonoid Φ)` and `setGF (posSolSet Φ)` (p. 548). -/
noncomputable def setGF (G : Set (ι → ℕ)) : MvPowerSeries ι ℤ :=
  fun d => by classical exact if ⇑d ∈ G then 1 else 0

/-- The monomial `x^β = ∏ᵢ xᵢ^{βᵢ}`. -/
noncomputable def monoVec (β : ι → ℕ) : MvPolynomial ι ℤ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) 1

/-- The vector `α ∈ ℕ^ι` as a vector of `ℚ^ι`. -/
def castQ (α : ι → ℕ) : ι → ℚ := fun i => (α i : ℚ)

/-- The `ℕ`-solutions of the system `Φα = 0`, `Ψα ≥ 0` of equations and inequalities (p. 548). -/
def ineqSolSet {μ : Type*} [Fintype μ] (Φ : Matrix κ ι ℤ) (Ψ : Matrix μ ι ℤ) : Set (ι → ℕ) :=
  {α | Φ.mulVec (fun i => (α i : ℤ)) = 0 ∧ ∀ j, 0 ≤ Ψ.mulVec (fun i => (α i : ℤ)) j}

/-- The matrix `[Φ 0; Ψ -I]` of the system obtained from `Φα = 0`, `Ψα ≥ 0` by introducing one
slack variable for each inequality (pp. 548-549). -/
def slackMatrix {μ : Type*} [Fintype μ] [DecidableEq μ] (Φ : Matrix κ ι ℤ) (Ψ : Matrix μ ι ℤ) :
    Matrix (κ ⊕ μ) (ι ⊕ μ) ℤ :=
  Matrix.fromBlocks Φ 0 Ψ (-1)

/-- The cone `C` of solutions of (4.10) in nonnegative rational numbers (p. 551). -/
def solCone (Φ : Matrix κ ι ℤ) : PointedCone ℚ (ι → ℚ) where
  carrier := {v | (∀ i, 0 ≤ v i) ∧ (Φ.map (Int.cast : ℤ → ℚ)).mulVec v = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb :=
    ⟨fun i => add_nonneg (ha.1 i) (hb.1 i), by rw [Matrix.mulVec_add, ha.2, hb.2, add_zero]⟩
  smul_mem' c v hv := by
    refine ⟨fun i => ?_, ?_⟩
    · change (0 : ℚ) ≤ (c : ℚ) * v i
      exact mul_nonneg c.2 (hv.1 i)
    · rw [show c • v = (c : ℚ) • v from rfl, Matrix.mulVec_smul, hv.2, smul_zero]

/-- The dimension `d = dim C` of the solution cone, the dimension of its linear span
(p. 551). -/
noncomputable def solDim (Φ : Matrix κ ι ℤ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (solCone Φ : Set (ι → ℚ)))

/-- The support `supp α = {i : αᵢ ≠ 0}` of a vector `α ∈ ℕ^ι` (p. 551). -/
def vecSupp (α : ι → ℕ) : Set ι := {i | α i ≠ 0}

/-- `β` is a completely fundamental element of a monoid `E`: `β ≠ 0`, and whenever
`nβ = α + α'` with `n ∈ ℙ` and `α, α' ∈ E`, then `α = iβ` and `α' = (n - i)β` for some
`0 ≤ i ≤ n` (p. 555). -/
def IsCompletelyFundamental {M : Type*} [AddMonoid M] (E : Set M) (β : M) : Prop :=
  β ∈ E ∧ β ≠ 0 ∧ ∀ n : ℕ, 0 < n → ∀ α ∈ E, ∀ α' ∈ E, n • β = α + α' →
    ∃ i ≤ n, α = i • β ∧ α' = (n - i) • β

/-- The set `CF(E)` of completely fundamental elements of `E` (p. 555). -/
def cfSet {M : Type*} [AddMonoid M] (E : Set M) : Set M := {β | IsCompletelyFundamental E β}

/-- The number `g(r)` of solutions `α ∈ E_Φ` with `a₁α₁ + ⋯ + a_mα_m = r` (p. 559). -/
noncomputable def levelCount (Φ : Matrix κ ι ℤ) (a : ι → ℤ) (r : ℕ) : ℕ :=
  {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = r}.ncard

/-- The generating function `G(λ) = ∑_{r ≥ 0} g(r) λ^r` of Lemma 4.5.17 (p. 559). -/
noncomputable def levelGF (Φ : Matrix κ ι ℤ) (a : ι → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun r => (levelCount Φ a r : ℤ)

/-- The specialization `xᵢ ↦ λ^{aᵢ}` of a polynomial in `x = (xᵢ)` to a rational function of
`λ` (p. 559). -/
noncomputable def specRat (a : ι → ℤ) : MvPolynomial ι ℤ →ₐ[ℤ] RatFunc ℚ :=
  MvPolynomial.aeval fun i => (RatFunc.X : RatFunc ℚ) ^ (a i)

end Diophantine

/-! ### Faces and triangulations of pointed cones (Section 4.5, pp. 549-552) -/

section Cones

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V]

/-- The dimension of a cone, the dimension of its linear span (p. 549). -/
noncomputable def coneDim (F : PointedCone 𝕜 V) : ℕ :=
  Module.finrank 𝕜 (Submodule.span 𝕜 (F : Set V))

/-- `R` is an extreme ray of `C`: a face of `C` of dimension `1` (p. 549). -/
def IsExtremeRay (C R : PointedCone 𝕜 V) : Prop := R.IsFaceOf C ∧ coneDim R = 1

/-- The boundary `∂C` of a cone: the union of its facets, the faces of dimension
`dim C - 1` (p. 550). -/
def coneBoundary (C : PointedCone 𝕜 V) : Set V :=
  ⋃ (F : PointedCone 𝕜 V) (_ : F.IsFaceOf C) (_ : coneDim F + 1 = coneDim C), (F : Set V)

/-- `Γ` is a triangulation of the cone `C`: a finite set of simplicial cones whose union is `C`,
containing every face of each of its members, any two of which meet in a common face (p. 550). -/
structure IsTriangulation (C : PointedCone 𝕜 V) (Γ : Finset (PointedCone 𝕜 V)) : Prop where
  simplicial : ∀ σ ∈ Γ, σ.IsSimplicial
  cover : ⋃ σ ∈ Γ, (σ : Set V) = C
  face_mem : ∀ σ ∈ Γ, ∀ F : PointedCone 𝕜 V, F.IsFaceOf σ → F ∈ Γ
  inter_face : ∀ σ ∈ Γ, ∀ τ ∈ Γ, (σ ⊓ τ).IsFaceOf σ ∧ (σ ⊓ τ).IsFaceOf τ

/-- `Γ̂`, the faces of a triangulation `Γ` ordered by inclusion with a `1̂` adjoined (p. 550).
A type synonym of `WithTop {σ // σ ∈ Γ}`, so that its interval structure is the one given
below. -/
def TriangHat (Γ : Finset (PointedCone 𝕜 V)) : Type _ := WithTop {σ // σ ∈ Γ}

namespace TriangHat

variable (Γ : Finset (PointedCone 𝕜 V))

instance : PartialOrder (TriangHat Γ) := inferInstanceAs (PartialOrder (WithTop {σ // σ ∈ Γ}))

instance : OrderTop (TriangHat Γ) := inferInstanceAs (OrderTop (WithTop {σ // σ ∈ Γ}))

instance : Fintype (TriangHat Γ) := inferInstanceAs (Fintype (WithTop {σ // σ ∈ Γ}))

noncomputable instance : DecidableEq (TriangHat Γ) := Classical.decEq _

open Classical in
noncomputable instance : LocallyFiniteOrder (TriangHat Γ) := Fintype.toLocallyFiniteOrder

/-- A face of `Γ` as an element of `Γ̂`. -/
def of {Γ : Finset (PointedCone 𝕜 V)} (σ : {σ // σ ∈ Γ}) : TriangHat Γ := WithTop.some σ

end TriangHat

variable {ι : Type*}

/-- The lattice points `E_σ = σ ∩ ℕ^ι` of a cone `σ ⊆ ℚ^ι` (p. 551, (4.15)). -/
def latticePts (σ : PointedCone ℚ (ι → ℚ)) : Set (ι → ℕ) := {α | castQ α ∈ σ}

/-- `Ē_σ`, the lattice points of `σ` lying in no smaller face `τ ⊂ σ` of `Γ` (p. 551,
(4.16)). -/
def latticePtsOpen (Γ : Finset (PointedCone ℚ (ι → ℚ))) (σ : PointedCone ℚ (ι → ℚ)) :
    Set (ι → ℕ) :=
  {u | u ∈ latticePts σ ∧ ∀ τ ∈ Γ, τ < σ → u ∉ latticePts τ}

end Cones

end RationalSeriesBasic

/-! ### Rational functions, recurrences and quasipolynomials (Sections 4.1-4.4) -/

section RationalSeriesOneVariable

open Finset Polynomial

variable {K : Type*}

section Field

variable [Field K]

/-- The power series `F` is the expansion of the rational function `r`: both have the same
image in the field of Laurent series `K((x))` (p. 535, `K[[x]] ∩ K(x)`). -/
def IsExpansion (F : PowerSeries K) (r : RatFunc K) : Prop :=
  (HahnSeries.ofPowerSeries ℤ K F : LaurentSeries K) = (r : LaurentSeries K)

/-- A nonzero polynomial does not vanish at `1/x`. -/
theorem aeval_inv_X_ne_zero {p : K[X]} (hp : p ≠ 0) :
    aeval (RatFunc.X⁻¹ : RatFunc K) p ≠ 0 :=
  sorry

/-- The substitution `x ↦ 1/x` on the field `K(x)` of rational functions:
`r(x) ↦ r(1/x)` (p. 541). -/
noncomputable def ratFuncInvX : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (aeval (RatFunc.X⁻¹ : RatFunc K)) fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero (aeval_inv_X_ne_zero (nonZeroDivisors.ne_zero hp))

end Field

section Recurrence

variable [Semiring K]

/-- The linear recurrence (4.2) attached to `Q = 1 + α₁ x + ⋯ + α_d x^d` (`d = deg Q`):
`f(n + d) + α₁ f(n + d - 1) + ⋯ + α_d f(n) = 0` for all `n ∈ ℕ`, written with the
coefficients `Q.coeff i = αᵢ` of `Q` (p. 535). -/
def SatisfiesRecurrence (Q : K[X]) (f : ℕ → K) : Prop :=
  ∀ n : ℕ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0

/-- The linear recurrence (4.2) attached to `Q` for a function on `ℤ`: it holds for all
`n ∈ ℤ` (p. 540). -/
def SatisfiesRecurrenceInt (Q : K[X]) (f : ℤ → K) : Prop :=
  ∀ n : ℤ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0

end Recurrence

/-- The function `n ↦ ∑ᵢ Pᵢ(n) γᵢⁿ` on `ℤ` of (4.3), for polynomials `P₁, …, P_k` and nonzero
scalars `γ₁, …, γ_k` (p. 536; p. 540: `n` may be negative). -/
noncomputable def expPolySum [Field K] {k : ℕ} (P : Fin k → K[X]) (γ : Fin k → K) (n : ℤ) : K :=
  ∑ i, (P i).eval (n : K) * γ i ^ n

/-- The exceptional correction `f₁` of Proposition 4.2.2 for `∑ f(n) xⁿ = P(x)/Q(x)`: writing
`P/Q = L(x) + R(x)/Q(x)` with `deg R < deg Q` (division algorithm, (4.7)), `f₁(n) = -[xⁿ] L`.
Its support is the exceptional set `E_f`, and `m(f) = max E_f` (pp. 539-540). -/
noncomputable def exceptionalCorrection [Field K] (P Q : K[X]) : ℕ →₀ K :=
  Finsupp.onFinset (P / Q).support (fun n => -(P / Q).coeff n) fun n h => by
    simpa using h

/-- For `f : ℤ → K`, the power series `F̄(x) = ∑_{n ≥ 1} f(-n) xⁿ` (p. 541). -/
noncomputable def negSeries [Semiring K] (f : ℤ → K) : PowerSeries K :=
  PowerSeries.mk fun n => if n = 0 then 0 else f (-(n : ℤ))

section Quasipolynomials

variable [Semiring K]

/-- `f : ℕ → K` is a quasipolynomial of quasiperiod `N` and degree at most `d`: its constituents
`f₀, …, f_{N-1}` all have degree at most `d` (p. 546). -/
def IsQuasipolynomialDegLE (N d : ℕ) (f : ℕ → K) : Prop :=
  0 < N ∧ ∃ p : ℕ → K[X], (∀ i < N, (p i).natDegree ≤ d) ∧
    ∀ n : ℕ, f n = (p (n % N)).eval (n : K)

end Quasipolynomials

end RationalSeriesOneVariable

/-! ### The boundary and interior of a triangulation (Section 4.5) -/

section PolyhedralTriangulations

section Triangulations

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V]

open Classical in
/-- The boundary `∂Γ = {σ ∈ Γ : σ ⊆ ∂C}` of a triangulation `Γ` of `C` (p. 550). -/
noncomputable def triangBoundary (C : PointedCone 𝕜 V) (Γ : Finset (PointedCone 𝕜 V)) :
    Finset (PointedCone 𝕜 V) :=
  Γ.filter fun σ => (σ : Set V) ⊆ coneBoundary C

open Classical in
/-- The interior `Γ° = Γ - ∂Γ` of a triangulation `Γ` of `C` (p. 550). -/
noncomputable def triangInterior (C : PointedCone 𝕜 V) (Γ : Finset (PointedCone 𝕜 V)) :
    Finset (PointedCone 𝕜 V) :=
  Γ \ triangBoundary C Γ

end Triangulations

end PolyhedralTriangulations

/-! ### Simplicial monoids (Section 4.5) -/

section PolyhedralSimplicialMonoids

variable {ι : Type*}

/-- The monoid `{γ ∈ ℕ^ι : nγ = a₁α₁ + ⋯ + a_tα_t for some n ∈ ℙ and aᵢ ∈ ℕ}` of the vectors
`α₁, …, α_t` (p. 553). -/
def simplicialMonoid {t : ℕ} (α : Fin t → ι → ℕ) : Set (ι → ℕ) :=
  {γ | ∃ n : ℕ, 0 < n ∧ ∃ c : Fin t → ℕ, n • γ = ∑ i, c i • α i}

/-- `α₁, …, α_t` are quasigenerators of `F ⊆ ℕ^ι`: they are linearly independent and `F` is
their simplicial monoid (p. 553). -/
def IsQuasigenerators (F : Set (ι → ℕ)) {t : ℕ} (α : Fin t → ι → ℕ) : Prop :=
  LinearIndependent ℚ (fun i => castQ (α i)) ∧ F = simplicialMonoid α

/-- `F ⊆ ℕ^ι` is a simplicial monoid: it has a set of quasigenerators (p. 553). -/
def IsSimplicialMonoid (F : Set (ι → ℕ)) : Prop :=
  ∃ (t : ℕ) (α : Fin t → ι → ℕ), IsQuasigenerators F α

/-- The interior `F̄ = {γ ∈ ℕ^ι : nγ = a₁α₁ + ⋯ + a_tα_t for some n ∈ ℙ and aᵢ ∈ ℙ}` of the
simplicial monoid with quasigenerators `α₁, …, α_t` (p. 553, (4.21)). -/
def simplicialInterior {t : ℕ} (α : Fin t → ι → ℕ) : Set (ι → ℕ) :=
  {γ | ∃ n : ℕ, 0 < n ∧ ∃ c : Fin t → ℕ, (∀ i, 0 < c i) ∧ n • γ = ∑ i, c i • α i}

/-- `D_F = {γ ∈ ℕ^ι : γ = a₁α₁ + ⋯ + a_tα_t, 0 ≤ aᵢ < 1}` (p. 553, (4.22)). -/
def paraSet {t : ℕ} (α : Fin t → ι → ℕ) : Set (ι → ℕ) :=
  {γ | ∃ b : Fin t → ℚ, (∀ i, 0 ≤ b i ∧ b i < 1) ∧ castQ γ = ∑ i, b i • castQ (α i)}

/-- `D̄_F = {γ ∈ ℕ^ι : γ = a₁α₁ + ⋯ + a_tα_t, 0 < aᵢ ≤ 1}` (p. 553, (4.23)). -/
def paraSetBar {t : ℕ} (α : Fin t → ι → ℕ) : Set (ι → ℕ) :=
  {γ | ∃ b : Fin t → ℚ, (∀ i, 0 < b i ∧ b i ≤ 1) ∧ castQ γ = ∑ i, b i • castQ (α i)}

variable [Fintype ι]

/-- The denominator `D(x) = ∏_{β ∈ CF(F)} (1 - x^β)` of Theorem 4.5.11 (p. 556). -/
noncomputable def cfDenom (F : Set (ι → ℕ)) : MvPolynomial ι ℤ :=
  ∏ᶠ β ∈ cfSet F, (1 - monoVec β)

/-- The Laurent monomial `x^γ = ∏ᵢ xᵢ^{γᵢ}` of `γ ∈ ℤ^ι`, a rational function (p. 558). -/
noncomputable def laurentMono (γ : ι → ℤ) : MvRatFunc ι :=
  ∏ i, algebraMap (MvPolynomial ι ℤ) (MvRatFunc ι) (MvPolynomial.X i) ^ γ i

end PolyhedralSimplicialMonoids

/-! ### Magic squares and polytopes (Section 4.6) -/

section PolyhedralPolytopes

open Finset Polynomial Pointwise

/-! ### Magic squares (Section 4.6.1) -/

section MagicSquares

/-- An `n × n` matrix `A` over `ℕ` is a magic square of line sum `r`: every row and every column
of `A` sums to `r` (p. 561). -/
def IsMagicSquare {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i, ∑ j, A i j = r) ∧ ∀ j, ∑ i, A i j = r

/-- `H_n(r)`, the number of `n × n` magic squares of line sum `r` (p. 561). -/
noncomputable def magicCount (n r : ℕ) : ℕ :=
  {A : Matrix (Fin n) (Fin n) ℕ | IsMagicSquare r A}.ncard

/-- The monoid `E` of `n × n` matrices over `ℕ` all of whose line sums are equal, the
`ℕ`-solutions of (4.27) (p. 561). -/
def equalLineSumMonoid (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {A | ∃ r, IsMagicSquare r A}

/-- `S_n(r)`, the number of symmetric `n × n` magic squares of line sum `r` (p. 564). -/
noncomputable def symMagicCount (n r : ℕ) : ℕ :=
  {A : Matrix (Fin n) (Fin n) ℕ | A.IsSymm ∧ IsMagicSquare r A}.ncard

/-- The monoid of symmetric `n × n` matrices over `ℕ` all of whose line sums are equal
(p. 565, Lemma 4.6.3). -/
def symEqualLineSumMonoid (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {A | A.IsSymm ∧ ∃ r, IsMagicSquare r A}

end MagicSquares

/-! ### Polytopes and lattice points (Section 4.6.2) -/

section Polytopes

variable {ι : Type*} [Fintype ι]

/-- A vector of `ℚ^ι` as a point of `ℝ^ι`. -/
def ratVec (a : ι → ℚ) : ι → ℝ := fun i => (a i : ℝ)

/-- A vector of `ℤ^ι` as a point of `ℝ^ι`. -/
def intVec (z : ι → ℤ) : ι → ℝ := fun i => (z i : ℝ)

/-- `P ⊆ ℝ^ι` is a rational convex polytope: the convex hull of finitely many points with
rational coordinates (p. 566). -/
def IsRationalPolytope (P : Set (ι → ℝ)) : Prop :=
  ∃ s : Finset (ι → ℚ), P = convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))

/-- `P ⊆ ℝ^ι` is an integral convex polytope: the convex hull of finitely many points with
integer coordinates (p. 569). -/
def IsIntegralPolytope (P : Set (ι → ℝ)) : Prop :=
  ∃ s : Finset (ι → ℤ), P = convexHull ℝ (intVec '' (s : Set (ι → ℤ)))

/-- The dimension `dim P` of `P ⊆ ℝ^ι`, the dimension of its affine span (p. 566). For `P = ∅`
this is `0`, not `-1`; every statement about `dim P` assumes `P` nonempty. -/
noncomputable def polytopeDim (P : Set (ι → ℝ)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ P).direction

/-- The bounded or unbounded polyhedron `{α ∈ ℝ^ι : α · δᵢ ≤ aᵢ for 1 ≤ i ≤ k}` cut out by
finitely many rational linear inequalities (p. 566). -/
def hPolyhedron {k : ℕ} (δ : Fin k → ι → ℚ) (a : Fin k → ℚ) : Set (ι → ℝ) :=
  {α | ∀ i, ∑ j, α j * (δ i j : ℝ) ≤ (a i : ℝ)}

/-- The lattice points `S ∩ ℤ^ι` of a set `S ⊆ ℝ^ι`. -/
def latticePoints (S : Set (ι → ℝ)) : Set (ι → ℤ) := {z | intVec z ∈ S}

/-- `i(P, n) = #(nP ∩ ℤ^ι)`, the number of lattice points of the dilate `nP` (p. 566). -/
noncomputable def ehrhartCount (P : Set (ι → ℝ)) (n : ℕ) : ℕ :=
  (latticePoints ((n : ℝ) • P)).ncard

/-- `ī(P, n) = #(nP° ∩ ℤ^ι)`, the number of lattice points of the dilate of the relative interior
`P°` (Mathlib's `intrinsicInterior`) of `P` (p. 566). -/
noncomputable def interiorEhrhartCount (P : Set (ι → ℝ)) (n : ℕ) : ℕ :=
  (latticePoints ((n : ℝ) • intrinsicInterior ℝ P)).ncard

/-- The monoid `E_P ⊆ ℕ^ι × ℕ` of the polyhedron cut out by `α · δᵢ ≤ aᵢ`: the pairs `(γ, t)`
with `γ · δᵢ ≤ aᵢ t` for all `i` (p. 567). -/
def ehrhartMonoid {k : ℕ} (δ : Fin k → ι → ℚ) (a : Fin k → ℚ) : Set ((ι → ℕ) × ℕ) :=
  {x | ∀ i, ∑ j, (x.1 j : ℚ) * δ i j ≤ a i * x.2}

/-- `den α`, the least positive integer `q` with `qα ∈ ℤ^ι` (p. 567): the least common multiple
of the denominators of the coordinates. -/
def vecDen (a : ι → ℚ) : ℕ := Finset.univ.lcm fun i => (a i).den

/-- The Ehrhart series `F(P, λ) = 1 + ∑_{n ≥ 1} i(P, n) λⁿ` (p. 567). -/
noncomputable def ehrhartSeries (P : Set (ι → ℝ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 1 else (ehrhartCount P n : ℚ)

/-- The vertices `V` of the polytope `conv s`, as the elements of `s` that are extreme points of
`conv s` (p. 566). -/
noncomputable def polytopeVertices (s : Finset (ι → ℚ)) : Finset (ι → ℚ) := by
  classical
  exact s.filter fun a => ratVec a ∈ (convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))).extremePoints ℝ

/-- The denominator `D(λ) = ∏_{α ∈ V} (1 - λ^{den α})` of the Ehrhart series of `conv s`, `V`
its vertex set (p. 567, Theorem 4.6.8). -/
noncomputable def ehrhartDenominator (s : Finset (ι → ℚ)) : ℚ[X] :=
  ∏ a ∈ polytopeVertices s, (1 - X ^ vecDen a)

/-- `ψ : ℝ^d → ℝ^ι` is a lattice chart of `P`: an injective affine map onto the affine span of `P`
under which a point of `ℝ^d` is integral exactly when its image is. Its inverse is the map
`φ : aff(P) → ℝ^d` of p. 569 with `φ(aff(P) ∩ ℤ^ι) = ℤ^d`. -/
def IsLatticeChart (P : Set (ι → ℝ)) {d : ℕ} (ψ : (Fin d → ℝ) →ᵃ[ℝ] (ι → ℝ)) : Prop :=
  Function.Injective ψ ∧ Set.range ψ = (affineSpan ℝ P : Set (ι → ℝ)) ∧
    ∀ x : Fin d → ℝ, (∃ z : ι → ℤ, ψ x = intVec z) ↔ ∃ y : Fin d → ℤ, x = intVec y

open Classical in
/-- The relative volume `ν(P) = vol(φ(P))` of `P`, computed through a lattice chart `ψ = φ⁻¹`
chosen among those of dimension `dim P` (`0` when there is none) (p. 569). A nonempty integral
polytope has a lattice chart, and every lattice chart gives the same value. -/
noncomputable def relVolume (P : Set (ι → ℝ)) : ℝ :=
  if h : ∃ ψ : (Fin (polytopeDim P) → ℝ) →ᵃ[ℝ] (ι → ℝ), IsLatticeChart P ψ then
    (MeasureTheory.volume (h.choose ⁻¹' P)).toReal
  else 0

end Polytopes

end PolyhedralPolytopes

/-! ### Digraphs, walks and factors of words (Sections 4.7.1-4.7.3) -/

section DigraphTransferMatrix

open Finset Polynomial

/-- A finite digraph `D = (V, E, φ)` (p. 573): a set `V` of vertices, a set `E` of edges, and the
map `φ(e) = (init e, fin e)`. Loops and multiple edges are allowed; finiteness of `V` and `E` is
assumed where it is used. -/
structure FinDigraph (V E : Type*) where
  /-- The initial vertex of an edge. -/
  init : E → V
  /-- The final vertex of an edge. -/
  fin : E → V

namespace FinDigraph

variable {V E R : Type*} (D : FinDigraph V E)

/-- `γ = e₁ ⋯ eₙ` is a walk of length `n` from `u` to `v` (p. 573): there is a vertex sequence
`u = x₀, x₁, …, xₙ = v` with `init eᵢ = x_{i-1}` and `fin eᵢ = xᵢ`. The empty walk (`n = 0`) goes
from `u` to `v` exactly when `u = v`. -/
def IsWalk {n : ℕ} (u v : V) (γ : Fin n → E) : Prop :=
  ∃ x : Fin (n + 1) → V, x 0 = u ∧ x (Fin.last n) = v ∧
    ∀ i : Fin n, D.init (γ i) = x i.castSucc ∧ D.fin (γ i) = x i.succ

/-- The walks of length `n` from `u` to `v` (p. 573). -/
noncomputable def walks [Fintype E] (n : ℕ) (u v : V) : Finset (Fin n → E) := by
  classical exact univ.filter fun γ => D.IsWalk u v γ

/-- `A_ij(n)`: the sum of the weights `w(Γ) = w(e₁) ⋯ w(eₙ)` of the walks `Γ` of length `n`
from `u` to `v` (p. 573). -/
noncomputable def walkWeight [Fintype E] [CommSemiring R] (w : E → R) (n : ℕ) (u v : V) : R :=
  ∑ γ ∈ D.walks n u v, ∏ i, w (γ i)

/-- The adjacency matrix of `D` with respect to the weight `w`: its `(u, v)` entry is the sum of
the weights of the edges from `u` to `v` (p. 573). -/
noncomputable def adjMatrix [Fintype E] [CommSemiring R] (w : E → R) : Matrix V V R :=
  fun u v => by classical exact ∑ e ∈ univ.filter (fun e => D.init e = u ∧ D.fin e = v), w e

/-- `F_ij(D, λ) = ∑_{n ≥ 0} A_ij(n) λⁿ` (p. 574). -/
noncomputable def walkGF [Fintype E] [CommSemiring R] (w : E → R) (u v : V) : PowerSeries R :=
  PowerSeries.mk fun n => D.walkWeight w n u v

/-- `C_D(n)`: the sum of the weights of the closed walks of length `n`, over all base vertices
(p. 574). -/
noncomputable def closedWalkWeight [Fintype V] [Fintype E] [CommSemiring R] (w : E → R)
    (n : ℕ) : R :=
  ∑ v, D.walkWeight w n v v

end FinDigraph

/-- The word `u` is a factor of the word `a = a₁ ⋯ aₙ` (p. 578): `a = x u y` for some words
`x, y`, i.e. `u` is a block of consecutive letters of `a`. -/
def IsFactor {S : Type*} {n : ℕ} (u : List S) (a : Fin n → S) : Prop :=
  u <:+: List.ofFn a

/-- The word `u` is a cyclic factor of `a = a₁ ⋯ aₙ` (p. 578, "subscripts modulo `n`"): for some
`i`, `u_k = a_{i+k}` for all `k < ℓ(u)`, the subscripts read modulo `n`. The factor may wrap
around `a` more than once. -/
def IsCyclicFactor {S : Type*} {n : ℕ} (u : List S) (a : Fin n → S) : Prop :=
  ∃ i : Fin n, ∀ (k : ℕ) (hk : k < u.length), u[k] = a ⟨(i + k) % n, Nat.mod_lt _ i.pos⟩

/-- `f(n)`: the number of words `a ∈ Sⁿ` with no factor in `F` (p. 578). -/
noncomputable def numAvoidingWords (S : Type*) [Fintype S] (F : Finset (List S)) (n : ℕ) : ℕ := by
  classical exact #(univ.filter fun a : Fin n → S => ∀ u ∈ F, ¬ IsFactor u a)

/-- `g(n)`: the number of words `a ∈ Sⁿ` with no cyclic factor in `F` (p. 578). -/
noncomputable def numCyclicAvoidingWords (S : Type*) [Fintype S] (F : Finset (List S)) (n : ℕ) :
    ℕ := by
  classical exact #(univ.filter fun a : Fin n → S => ∀ u ∈ F, ¬ IsCyclicFactor u a)

/-- `f_S(n)`: the number of permutations `w ∈ 𝔖ₙ` with `w_i - i ∈ S` for all `i` (p. 580). -/
noncomputable def numBandPerms (S : Finset ℤ) (n : ℕ) : ℕ := by
  classical exact #(univ.filter fun w : Equiv.Perm (Fin n) => ∀ i, ((w i : ℤ) - i) ∈ S)

/-- `g_S(n)`: the number of permutations `w ∈ 𝔖ₙ` such that for every `i` some `j ∈ S` has
`w_i - i ≡ j (mod n)` (p. 580). -/
noncomputable def numCyclicBandPerms (S : Finset ℤ) (n : ℕ) : ℕ := by
  classical exact
    #(univ.filter fun w : Equiv.Perm (Fin n) => ∀ i, ∃ j ∈ S, (w i : ℤ) - i ≡ j [ZMOD n])

/-- The sequence `g` agrees for all large `n` with the coefficients of `-λ Q'(λ) / Q(λ)` for some
`Q ∈ ℚ[λ]` with `Q(0) = 1`: there is `c` with `∑ c(n) λⁿ · Q = -λ Q'` and `c(n) = g(n)` for `n`
large (the reading of "suitably interpreting `g(n)` for small `n`", p. 580). -/
def IsEventuallyLogDerivGF (g : ℕ → ℚ) : Prop :=
  ∃ Q : ℚ[X], Q.coeff 0 = 1 ∧ ∃ c : ℕ → ℚ,
    PowerSeries.mk c * (Q : PowerSeries ℚ) = ((-(X * derivative Q) : ℚ[X]) : PowerSeries ℚ) ∧
    ∃ N, ∀ n ≥ N, c n = g n

end DigraphTransferMatrix

/-! ### Free monoids and compositions (Sections 4.7.4-4.7.5) -/

section DigraphFreeMonoids

open Finset PowerSeries

open scoped Computability

section FreeMonoids

variable {α R : Type*} [CommRing R]

open Classical in
/-- The generating function `C(λ) = ∑_{u ∈ C} w(u) λ^{ℓ(u)}` of a set `C` of words over a finite
alphabet: the coefficient of `λⁿ` is `∑_{u ∈ Cₙ} w(u)`, the words of length `n` being enumerated as
`List.ofFn v` for `v : Fin n → α` (p. 581). -/
noncomputable def wordGF [Fintype α] (w : α → R) (C : Language α) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ v : Fin n → α with List.ofFn v ∈ C, ∏ i, w (v i)

/-- Unique circular factorization (UCF) of `B*` (p. 581): whenever `u = b₁ ⋯ b_k` with `bᵢ ∈ B`
is written `u = x y` and the cyclic shift `y x` lies in `B*`, the cut between `x` and `y` is one
of the cuts of the factorization, i.e. `x = b₁ ⋯ b_j` for some `j`. (The book takes `i ∈ [n]`,
i.e. `y ≠ []`; for `y = []` the conclusion holds with `j = k`.) -/
def HasUCF (B : Language α) : Prop :=
  ∀ L : List (List α), (∀ b ∈ L, b ∈ B) → ∀ x y : List α, x ++ y = L.flatten →
    y ++ x ∈ B∗ → ∃ j, x = (L.take j).flatten

/-- `B*` is very pure (p. 581): it is freely generated by `B` and has unique circular
factorization. -/
def IsVeryPure (B : Language α) : Prop :=
  InformationTheory.UniquelyDecodable (B : Set (List α)) ∧ HasUCF B

/-- The set of all `A*`-conjugates (cyclic shifts) of the words of `C` (p. 583); as a set, each
conjugate is counted once, which is the book's "distinct `A*`-conjugates". -/
def rotClosure (C : Language α) : Language α :=
  {v | ∃ u ∈ C, u ~r v}

/-- `B̃(λ) = ∑_{n ≥ 1} g(n) λⁿ`, where `g(n) = ∑ w(u)` over the distinct `A*`-conjugates `u` of the
words of `B*` of length `n` (p. 583). -/
noncomputable def circGF [Fintype α] (w : α → R) (B : Language α) : PowerSeries R :=
  wordGF w (rotClosure B∗ \ {[]})

end FreeMonoids

section Compositions

variable {R : Type*} [CommRing R]

/-- The series `∑_{n ≥ 1} g(n) xⁿ` of a function `g` on the positive integers (its value at `0` is
not used); this is the book's `F_i(x) = ∑_{n ≥ 1} f_i(n) xⁿ` and `F(x) = ∑_{n ≥ 1} f(n) xⁿ`
(p. 593). -/
noncomputable def posSeries (g : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 0 else g n

/-- The sum (4.47) (p. 592): for `f₁, …, f_k`, written `f i` with `i : Fin k` (so `f i` is the
book's `f_{i+1}`), `f(n)` is the sum over all compositions `n₁ + ⋯ + n_{s+k-1} = n` with `s ≥ 0`
of `∏_{j=1}^{s} (f₁(n_j) + f₂(n_{j+1}) + ⋯ + f_k(n_{j+k-1}))`, the term with `s = 0` being `1`. -/
def compositionSum {k : ℕ} (f : Fin k → ℕ → R) (n : ℕ) : R :=
  ∑ c : Composition n with k - 1 ≤ c.length,
    ∏ j ∈ range (c.length - (k - 1)), ∑ i : Fin k, f i (c.blocks.getD (j + i) 0)

/-- The generating function `F(x) = ∑_{n ≥ 1} f(n) xⁿ` of the sum (4.47) (p. 593). -/
noncomputable def compositionGF {k : ℕ} (f : Fin k → ℕ → R) : PowerSeries R :=
  posSeries (compositionSum f)

/-- The Hadamard product `F_{i₁} ∗ ⋯ ∗ F_{i_r}` of the series `F i`, `i ∈ I`, in the convention
of Proposition 4.7.20 that the empty product is `J = x / (1 - x)`: the coefficient of `x^m` is
`∏_{i ∈ I} [x^m] F i` for `m ≥ 1`, and the constant coefficient is `0` (p. 594). -/
noncomputable def hadamardFinsetProd {ι : Type*} (F : ι → PowerSeries R) (I : Finset ι) :
    PowerSeries R :=
  PowerSeries.mk fun m => if m = 0 then 0 else ∏ i ∈ I, coeff m (F i)

open Classical in
/-- The `(v, v')`-entry of the matrix `A_k` of Proposition 4.7.20 (p. 594), for
`v = (ε₁, …, ε_{k-1})`, `v' = (ε'₁, …, ε'_{k-1}) ∈ {0, 1}^{k-1}` (with `true` for `1`, and `εᵢ` the
value of `v` at `i - 1`): it is `0` if `ε_{i+1} = 1` and `ε'_i = 0` for some `1 ≤ i ≤ k - 2`, and
otherwise the Hadamard product `F_{i₁} ∗ ⋯ ∗ F_{i_r}` over
`{i ∈ [k] : ε_{k-i+1} = 0, ε'_{k-i} = 1}`, with `ε_k = 0`, `ε'_0 = 1` and the empty product `J`.
Here `i : Fin k` stands for the book's index `i + 1`. -/
noncomputable def transferEntry (k : ℕ) (f : Fin k → ℕ → R) (v v' : Fin (k - 1) → Bool) :
    PowerSeries R :=
  let ε : ℕ → Bool := fun i =>
    if h : 1 ≤ i ∧ i ≤ k - 1 then v ⟨i - 1, Nat.sub_one_lt_of_le h.1 h.2⟩ else false
  let ε' : ℕ → Bool := fun i =>
    if h : 1 ≤ i ∧ i ≤ k - 1 then v' ⟨i - 1, Nat.sub_one_lt_of_le h.1 h.2⟩ else true
  if ∃ i ∈ Icc 1 (k - 2), ε (i + 1) = true ∧ ε' i = false then 0 else
    hadamardFinsetProd (fun i => posSeries (f i))
      {i : Fin k | ε (k - i.val) = false ∧ ε' (k - i.val - 1) = true}

/-- The `2^{k-1} × 2^{k-1}` matrix `A_k` of Proposition 4.7.20 (p. 594), with rows and columns
indexed by `V = {0, 1}^{k-1}`. -/
noncomputable def compositionTransferMatrix (k : ℕ) (f : Fin k → ℕ → R) :
    Matrix (Fin (k - 1) → Bool) (Fin (k - 1) → Bool) (PowerSeries R) :=
  Matrix.of (transferEntry k f)

end Compositions

end DigraphFreeMonoids

/-! ## Chapter 5 -/

/-! ### Volume 1 definitions in which Chapter 5 is stated -/

section PowerSeriesBinomialPow

open PowerSeries

/-- Example 1.1.10: the binomial power `(1 + F) ^ λ = ∑ (λ choose n) F ^ n`, the composition of
the binomial series of `λ` with `F`. The exponent lives in any binomial ring `R` (a complex
number, or an indeterminate when `R` is a polynomial ring). -/
noncomputable def binomialPow {R A : Type*} [CommRing R] [BinomialRing R] [CommRing A]
    [Algebra R A] (r : R) (F : PowerSeries A) : PowerSeries A :=
  (binomialSeries A r).subst F

open Classical in
/-- The partitions of a finite set `S`, ordered by refinement, form a locally finite order. -/
noncomputable instance instLocallyFiniteOrderFinpartition {β : Type*} [DecidableEq β]
    (S : Finset β) : LocallyFiniteOrder (Finpartition S) := Fintype.toLocallyFiniteOrder

end PowerSeriesBinomialPow

section ExponentialFormulaBasic

open Finset PowerSeries

/-! ### Partitions of a finite set (Sections 5.1, 5.5) -/

/-- `Π_n`: the partitions of `[n] = {0, …, n - 1}`, ordered by refinement (EC2 p. 3; the order,
lattice and finiteness instances are Mathlib's and Chapter 3's). -/
abbrev SetPartitionLattice (n : ℕ) : Type := Finpartition (univ : Finset (Fin n))

/-! ### The series `∑ f(n) xⁿ / n` (Sections 5.1, 5.5) -/

/-- `∑_{n ≥ 1} f(n) xⁿ / n` (EC2 p. 6, Corollaries 5.1.8 and 5.1.9). The coefficient of `x⁰` is
`0` whatever `f 0` is. -/
noncomputable def cycleSeries {K : Type*} [CommRing K] [Algebra ℚ K] (f : ℕ → K) :
    PowerSeries K :=
  PowerSeries.mk fun n => algebraMap ℚ K (n : ℚ)⁻¹ * f n

/-! ### Composition of power series (Sections 5.1-5.4) -/

/-- `g` is a compositional inverse of `f`: both have zero constant term and
`f(g(x)) = g(f(x)) = x` (EC2 p. 14, Example 5.2.5; recalled p. 36). -/
def IsCompInverse {K : Type*} [CommRing K] (f g : PowerSeries K) : Prop :=
  constantCoeff f = 0 ∧ constantCoeff g = 0 ∧ f.subst g = X ∧ g.subst f = X

end ExponentialFormulaBasic

/-! ### The exponential and compositional formulas (Sections 5.1-5.2) -/

section ExponentialFormula

open Finset PowerSeries

section Sums

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- (5.1): `h(#X) = ∑_{(S,T)} f(#S) g(#T)` over the weak ordered partitions `(S, T)` of
`X = [n]` into two blocks (`T = X \ S`). -/
def subsetConvolution (f g : ℕ → K) (n : ℕ) : K :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset, f #S * g (n - #S)

/-- Proposition 5.1.3's `h`: `∑ f_1(#T_1) ⋯ f_k(#T_k)` over the weak ordered partitions
`(T_1, …, T_k)` of `[n]`, a weak ordered partition being the map sending each element to the
index of its block. -/
def orderedPartitionSum {k : ℕ} (f : Fin k → ℕ → K) (n : ℕ) : K :=
  ∑ c : Fin n → Fin k, ∏ i, f i #{x | c x = i}

/-- (5.3): `∑_{π = {B_1, …, B_k} ∈ Π(S)} f(#B_1) ⋯ f(#B_k) g(k)`, for any finite set `S`. At
`S = ∅` it is `g 0` (one partition, with no blocks). -/
noncomputable def partitionSum {α : Type*} [DecidableEq α] (f g : ℕ → K) (S : Finset α) : K :=
  ∑ π : Finpartition S, (∏ B ∈ π.parts, f #B) * g #π.parts

/-- (5.10): `∑_{π ∈ 𝔖(α)} f(#C_1) ⋯ f(#C_k) g(k)` over the permutations of `α`, `C_1, …, C_k`
the cycles of `π` (fixed points included). -/
noncomputable def permutationSum {α : Type*} [Fintype α] [DecidableEq α] (f g : ℕ → K) : K :=
  ∑ w : Equiv.Perm α, (w.partition.parts.map f).prod * g (numCycles w)

end Sums

/-! #### The partition induced on the blocks below a block (p. 7) -/

section InducedBlockPartition

variable {α : Type*} [DecidableEq α] {S : Finset α}

open Classical in
/-- For partitions `σ, π, τ` of `S` and a block `B` of `π`: the partition of the set
`σ_B = {C ∈ σ | C ⊆ B}` into the classes of the relation "`C` and `C'` lie in the same blocks of
`τ`", i.e. `C ~ C'` iff `{D ∈ τ | C ⊆ D} = {D ∈ τ | C' ⊆ D}`. For `σ ≤ τ ≤ π` its blocks are the
sets `σ_D`, `D ∈ τ`, `D ⊆ B`. -/
noncomputable def inducedBlockPartition (σ π τ : Finpartition S) (B : π.parts) :
    Finpartition (univ : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}) :=
  Finpartition.ofSetoid (Setoid.ker fun C : {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}} =>
    {D ∈ τ.parts | C.1 ⊆ D})

end InducedBlockPartition

/-! #### Multiplicative functions on `Π = (Π_1, Π_2, …)` (pp. 7-8) -/

section Multiplicative

/-- A sequence `F = (F_1, F_2, …)` with `F_n` in the incidence algebra `I(Π_n, K)`, indexed by all
`n : ℕ` (`Π_0` is a point). It is a ring under componentwise convolution, (5.12). -/
abbrev PartitionIncidence (K : Type*) [CommRing K] : Type _ :=
  ∀ n : ℕ, IncidenceAlgebra K (SetPartitionLattice n)

variable {K : Type*} [CommRing K]

/-- `F` is multiplicative with function `f`: for `σ ≤ π` in `Π_n`,
`F_n(σ, π) = ∏_{B ∈ π} f(#{C ∈ σ : C ⊆ B})`, i.e. `f(1)^{a_1} ⋯ f(n)^{a_n}` with `a_i` the number
of blocks of `π` that are unions of exactly `i` blocks of `σ` (p. 7). -/
def IsPartitionMultiplicativeWith (F : PartitionIncidence K) (f : ℕ → K) : Prop :=
  ∀ n (σ π : SetPartitionLattice n), σ ≤ π →
    F n σ π = ∏ B ∈ π.parts, f #{C ∈ σ.parts | C ⊆ B}

/-- `F` is a multiplicative function on `Π` (p. 7). -/
def IsPartitionMultiplicative (F : PartitionIncidence K) : Prop :=
  ∃ f, IsPartitionMultiplicativeWith F f

/-- `M(Π) = M(Π, K)`: the set of multiplicative functions on `Π` (p. 8). -/
def multiplicativeFunctions (K : Type*) [CommRing K] : Set (PartitionIncidence K) :=
  {F | IsPartitionMultiplicative F}

/-- The map `φ` of Theorem 5.1.11: `φ(F) = ∑_{n ≥ 1} F_n(0̂, 1̂) xⁿ / n!` (p. 8). -/
noncomputable def multiplicativeEGF [Algebra ℚ K] (F : PartitionIncidence K) : PowerSeries K :=
  egf fun n => if n = 0 then 0 else F n ⊥ ⊤

end Multiplicative

end ExponentialFormula

/-! ### Trees (Section 5.3) -/

section Tree

open Finset PowerSeries

open scoped Computability

/-- A planted forest on `V` (p. 23): a predecessor map `π : V → V ⊔ {⊥}` (`none` is `⊥`), extended
by `π(⊥) = ⊥`, such that every `v ∈ V` reaches `⊥` after finitely many steps. -/
structure PlantedForest (V : Type*) where
  /-- The predecessor of a vertex, `none` for a root. -/
  parent : V → Option V
  exists_iterate_eq_none : ∀ v, ∃ j, (fun o => o.bind parent)^[j] (some v) = none

/-- Two planted forests with the same predecessor map are equal. -/
@[ext]
theorem PlantedForest.ext {V : Type*} {x y : PlantedForest V} (parent : x.parent = y.parent) :
    x = y :=
  sorry

namespace PlantedForest

variable {V : Type*}

instance [Finite V] : Finite (PlantedForest V) :=
  Finite.of_injective PlantedForest.parent fun _ _ h => PlantedForest.ext h

noncomputable instance [Finite V] : Fintype (PlantedForest V) := Fintype.ofFinite _

variable [Fintype V] [DecidableEq V]

/-- The roots `{v ∈ V : π(v) = ⊥}` of a planted forest (p. 23). -/
def roots (σ : PlantedForest V) : Finset V :=
  univ.filter fun v => σ.parent v = none

/-- The successors (children) `{u ∈ V : π(u) = v}` of a vertex `v` (p. 29). -/
def children (σ : PlantedForest V) (v : V) : Finset V :=
  univ.filter fun u => σ.parent u = some v

/-- The degree `deg_σ v` of `v`, its number of successors (p. 29); `v` is an endpoint iff
`deg_σ v = 0`, and for `V = [n]` the ordered degree sequence `Δ(σ)` is the function
`σ.numChildren`. -/
def numChildren (σ : PlantedForest V) (v : V) : ℕ :=
  #(σ.children v)

/-- `rᵢ(σ)`, the number of vertices of degree `i` (p. 30); `type σ = (r₀(σ), r₁(σ), …)`. -/
def typeCount (σ : PlantedForest V) (i : ℕ) : ℕ :=
  #(univ.filter fun v => σ.numChildren v = i)

end PlantedForest

/-- `p_k(n)`, the number of planted forests on `[n]` with `k` components (p. 23). -/
noncomputable def numPlantedForests (k n : ℕ) : ℕ :=
  #(univ.filter fun σ : PlantedForest (Fin n) => #σ.roots = k)

/-- `r(n) = p₁(n)`, the number of rooted trees on `[n]` (p. 23). -/
noncomputable def numRootedTrees (n : ℕ) : ℕ :=
  numPlantedForests 1 n

/-- `p_S(n)`, the number of planted forests on `[n]` with root set `S` (p. 23). -/
noncomputable def numPlantedForestsWithRoots (n : ℕ) (S : Finset (Fin n)) : ℕ :=
  #(univ.filter fun σ : PlantedForest (Fin n) => σ.roots = S)

open Classical in
/-- `t(n)`, the number of free trees on `[n]`, i.e. of simple graphs on `[n]` that are trees
(p. 24). -/
noncomputable def numFreeTrees (n : ℕ) : ℕ :=
  #(univ.filter fun G : SimpleGraph (Fin n) => G.IsTree)

/-- `p(n)`, the number of planted forests on `[n]` (p. 24). -/
noncomputable def numAllPlantedForests (n : ℕ) : ℕ :=
  Fintype.card (PlantedForest (Fin n))

/-- `R(x) = ∑_{n ≥ 0} r(n) xⁿ / n!` in `K[[x]]` (p. 23). -/
noncomputable def rootedTreeEGF (K : Type*) [CommRing K] [Algebra ℚ K] : PowerSeries K :=
  egf fun n => (numRootedTrees n : K)

/-- The weight `φ(w₁ ⋯ w_j) = ∑ φ(wᵢ)` of a word, `φ(xᵢ) = i - 1` (p. 31). -/
def lukWeight (w : List ℕ) : ℤ :=
  (w.map fun i => (i : ℤ) - 1).sum

/-- The Łukasiewicz words `𝓑` (5.50): `φ(w) = -1`, and `φ(u) ≥ 0` whenever `w = uv` with
`v ≠ 1`. The monoid `𝓑*` is `lukasiewicz∗`. -/
def lukasiewicz : Language ℕ :=
  {w | lukWeight w = -1 ∧ ∀ u v, w = u ++ v → v ≠ [] → 0 ≤ lukWeight u}

/-- Plane trees (p. 30): `node [τ₁, …, τ_j]` is a root whose subtrees, in order, are `τ₁, …, τ_j`.
-/
inductive PlaneTree : Type
  | node : List PlaneTree → PlaneTree

/-- A plane forest: a finite sequence of plane trees, its components (p. 30). -/
abbrev PlaneForest : Type := List PlaneTree

mutual

/-- The number of vertices of a plane tree. -/
def PlaneTree.numVertices : PlaneTree → ℕ
  | .node ts => 1 + PlaneTree.forestNumVertices ts

/-- The number of vertices `N(τ₁, …, τ_k) = ∑ N(τᵢ)` of a plane forest (p. 30). -/
def PlaneTree.forestNumVertices : PlaneForest → ℕ
  | [] => 0
  | t :: ts => t.numVertices + PlaneTree.forestNumVertices ts

end

mutual

/-- `rᵢ` of a plane tree, the number of its vertices of degree `i`. -/
def PlaneTree.typeCount (i : ℕ) : PlaneTree → ℕ
  | .node ts => (if ts.length = i then 1 else 0) + PlaneTree.forestTypeCount i ts

/-- `rᵢ` of a plane forest (p. 30), the number of its vertices of degree `i`. -/
def PlaneTree.forestTypeCount (i : ℕ) : PlaneForest → ℕ
  | [] => 0
  | t :: ts => t.typeCount i + PlaneTree.forestTypeCount i ts

end

mutual

/-- The word `w(⟨τ₁, …, τ_j⟩) = x_j w(τ₁) ⋯ w(τ_j)` of a plane tree. -/
def PlaneTree.word : PlaneTree → List ℕ
  | .node ts => ts.length :: PlaneTree.forestWord ts

/-- The word `w(τ₁, …, τ_k) = w(τ₁) ⋯ w(τ_k)` of a plane forest (p. 34): the degrees of its
vertices read in preorder. -/
def PlaneTree.forestWord : PlaneForest → List ℕ
  | [] => []
  | t :: ts => t.word ++ PlaneTree.forestWord ts

end

end Tree

/-! ### The Lagrange inversion formula (Section 5.4) -/

section PowerSeriesLagrange

open PowerSeries

variable {K : Type*} [Field K]

/-- The substitution `H(g(x))` of a power series `g` (with `g(0) = 0`) into a Laurent series `H`:
writing `H = x^{ord H} · P_H` with `P_H` the power-series part of `H`, it is
`g^{ord H} · P_H(g)`, that is `∑ᵢ hᵢ gⁱ` (EC2 pp. 38, 42). -/
noncomputable def laurentSubst (g : PowerSeries K) (H : LaurentSeries K) : LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K g ^ H.order *
    HahnSeries.ofPowerSeries ℤ K (H.powerSeriesPart.subst g)

end PowerSeriesLagrange

/-! ### Exponential structures (Section 5.5) -/

section ExponentialFormulaStructures

open Finset PowerSeries

universe u

section ExponentialStructure

variable (Q : ℕ → Type u) [∀ n, PartialOrder (Q n)] [∀ n, Fintype (Q n)]

/-- An exponential structure (Definition 5.5.1, p. 45): finite posets `Q₁, Q₂, …` such that, for
every `n ≥ 1`, (E1) `Q n` has a greatest element and every maximal chain of `Q n` has `n`
elements; (E2) every upper interval `[π, 1̂]` is isomorphic to a partition lattice `Π_k`; (E3) for
every minimal `ρ ≤ π` there are positive `b₁, …, b_m` with `∑ bⱼ = n`,
`[ρ, π] ≅ Π_{b₁} × ⋯ × Π_{b_m}` and `Λ_π = {σ | σ ≤ π} ≅ Q_{b₁} × ⋯ × Q_{b_m}`. The poset `Q 0`
plays no role. -/
structure IsExponentialStructure : Prop where
  exists_greatest : ∀ n, 0 < n → ∃ t : Q n, ∀ x, x ≤ t
  ncard_of_isMaxChain : ∀ n, 0 < n → ∀ c : Set (Q n), IsMaxChain (· ≤ ·) c → c.ncard = n
  exists_orderIso_Icc_top : ∀ n, 0 < n → ∀ π t : Q n, (∀ x, x ≤ t) →
    ∃ k, Nonempty (Set.Icc π t ≃o SetPartitionLattice k)
  exists_decomposition : ∀ n, 0 < n → ∀ π ρ : Q n, IsMin ρ → ρ ≤ π →
    ∃ (m : ℕ) (b : Fin m → ℕ), (∀ j, 0 < b j) ∧ ∑ j, b j = n ∧
      Nonempty (Set.Icc ρ π ≃o ((j : Fin m) → SetPartitionLattice (b j))) ∧
      Nonempty (Set.Iic π ≃o ((j : Fin m) → Q (b j)))

/-- The denominator function: `M(n)` is the number of minimal elements of `Q n` for `n ≥ 1`, and
`M(0) = 1` (p. 45). -/
noncomputable def denomSeq (n : ℕ) : ℕ :=
  if n = 0 then 1 else {ρ : Q n | IsMin ρ}.ncard

variable {Q}

/-- The partition `μ` of `n` is realized at `π ∈ Q n`: for some minimal `ρ ≤ π` and some positive
`b₁, …, b_m` with parts `μ`, `[ρ, π] ≅ ∏ Π_{bⱼ}` and `Λ_π ≅ ∏ Q_{bⱼ}` as in (E3). -/
def IsRealizedType {n : ℕ} (π : Q n) (μ : Nat.Partition n) : Prop :=
  ∃ (ρ : Q n) (m : ℕ) (b : Fin m → ℕ), IsMin ρ ∧ ρ ≤ π ∧ univ.val.map b = μ.parts ∧
    Nonempty (Set.Icc ρ π ≃o ((j : Fin m) → SetPartitionLattice (b j))) ∧
    Nonempty (Set.Iic π ≃o ((j : Fin m) → Q (b j)))

open Classical in
/-- The type `λ(π)` of `π ∈ Q n` (p. 45): one partition of `n` realized at `π`, chosen (one fixed
partition of `n` if none is). -/
noncomputable def expType {n : ℕ} (π : Q n) : Nat.Partition n :=
  if h : ∃ μ, IsRealizedType π μ then Classical.choose h else Nat.Partition.indiscrete n

/-- `|π|`, the number of parts of the type of `π` (p. 45). -/
noncomputable def expRank {n : ℕ} (π : Q n) : ℕ := (expType π).parts.card

variable (Q)

/-- The generating function `∑_{n ≥ 0} a(n) xⁿ / (n! M(n))` (Theorem 5.5.4, p. 47). -/
noncomputable def denomEGF {K : Type*} [CommRing K] [Algebra ℚ K] (a : ℕ → K) : PowerSeries K :=
  PowerSeries.mk fun n => algebraMap ℚ K ((n.factorial * denomSeq Q n : ℚ)⁻¹) * a n

end ExponentialStructure

/-! #### `r`-partitions (Example 5.5.2(d)) -/

section RPartitions

variable {r : ℕ} {α : Type*} [DecidableEq α]

/-- The `j`-th slice `C_j = {x | (j, x) ∈ C}` of a set `C` of pairs (p. 46). -/
def pairSlice (C : Finset (Fin r × α)) (j : Fin r) : Finset α :=
  (C.filter fun x => x.1 = j).image Prod.snd

/-- A partition of `X ⊆ [r] × S` is balanced: all slices of each block have the same size. -/
def IsBalanced {X : Finset (Fin r × α)} (σ : Finpartition X) : Prop :=
  ∀ C ∈ σ.parts, ∀ j j' : Fin r, #(pairSlice C j) = #(pairSlice C j')

variable (r) in
/-- `Bal(X)`: the balanced partitions of `X ⊆ [r] × S`, ordered by refinement (p. 46). -/
def BalancedPartition (X : Finset (Fin r × α)) : Type _ := {σ : Finpartition X // IsBalanced σ}

instance (X : Finset (Fin r × α)) : PartialOrder (BalancedPartition r X) :=
  Subtype.partialOrder _

variable (r α) in
/-- The `r`-partitions of `α` (Example 5.5.2(d), p. 46): the balanced partitions of `[r] × α`.
The book's `r`-tuple of blocks `(B₁, …, B_r)` is the block `⋃ⱼ {j} × Bⱼ`. -/
abbrev RPartition [Fintype α] : Type _ := BalancedPartition r (univ : Finset (Fin r × α))

/-- The `j`-th slice partition `π_j = {B_j | B ∈ π}` of an `r`-partition (p. 46). -/
def RPartition.slicePartition [Fintype α] (π : RPartition r α) (j : Fin r) : Finset (Finset α) :=
  π.1.parts.image fun B => pairSlice B j

end RPartitions

/-! #### Matrices with equal line sums (pp. 51-53) -/

section LineSumMatrices

open Classical in
/-- `𝓜(n, r)`, the finite set of `n × n` matrices over `ℕ` with every line sum `r` (p. 51). -/
noncomputable def lineSumMatrices (n r : ℕ) : Finset (Matrix (Fin n) (Fin n) ℕ) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => range (r + 1)).filter (IsMagicSquare r ·)

/-- `(S, T)` is a component of `A` for the line sum `r` (p. 51): `S, T` nonempty, `#S = #T`, and
every row and column of the submatrix `A(S, T)` sums to `r`. -/
def IsLineSumComponent {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) (S T : Finset (Fin n)) :
    Prop :=
  S.Nonempty ∧ T.Nonempty ∧ #S = #T ∧ (∀ i ∈ S, ∑ j ∈ T, A i j = r) ∧
    ∀ j ∈ T, ∑ i ∈ S, A i j = r

/-- `(S, T)` is an irreducible component of `A`: a component containing no other component
(p. 51). `A` is irreducible when `(univ, univ)` is an irreducible component. -/
def IsIrreducibleComponent {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (S T : Finset (Fin n)) : Prop :=
  IsLineSumComponent r A S T ∧
    ∀ S' T', IsLineSumComponent r A S' T' → S' ⊆ S → T' ⊆ T → S' = S ∧ T' = T

open Classical in
/-- The irreducible components of `A`. -/
noncomputable def irreducibleComponents {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter fun p => IsIrreducibleComponent r A p.1 p.2

open Classical in
/-- `h_r(a₁, …, aₙ)`: the number of `A ∈ 𝓜(n, r)` with exactly `a i` irreducible components
`(S, T)` with `#S = i + 1`, for every `i : Fin n` (Proposition 5.5.8, p. 51). -/
noncomputable def numByIrreducibleType (n r : ℕ) (a : Fin n → ℕ) : ℕ :=
  #{A ∈ lineSumMatrices n r |
    ∀ i : Fin n, #{p ∈ irreducibleComponents r A | #p.1 = i.1 + 1} = a i}

open Classical in
/-- `f_r(n)`: the number of irreducible `A ∈ 𝓜(n, r)` (Proposition 5.5.8, p. 51). -/
noncomputable def numIrreducible (n r : ℕ) : ℕ :=
  #{A ∈ lineSumMatrices n r | IsIrreducibleComponent r A univ univ}

open Classical in
/-- `H*(n, r)`: the number of `A ∈ 𝓜(n, r)` with no entry equal to `r` (Corollary 5.5.9(b)). -/
noncomputable def numLineSumNoEntryEq (n r : ℕ) : ℕ :=
  #{A ∈ lineSumMatrices n r | ∀ i j, A i j ≠ r}

/-- The series `∑_{n ≥ 0} a(n) xⁿ / n!²` (Proposition 5.5.8 - Corollary 5.5.11). -/
noncomputable def sqFactorialSeries {K : Type*} [CommRing K] [Algebra ℚ K] (a : ℕ → K) :
    PowerSeries K :=
  PowerSeries.mk fun n => algebraMap ℚ K ((n.factorial ^ 2 : ℚ)⁻¹) * a n

end LineSumMatrices

end ExponentialFormulaStructures

/-! ### Oriented trees and the Matrix-Tree Theorem (Section 5.6) -/

section DigraphOrientedTrees

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- `outdeg v`: the number of edges with initial vertex `v` (p. 54). -/
noncomputable def outdeg [Fintype E] (v : V) : ℕ := by
  classical exact #(univ.filter fun e => D.init e = v)

/-- `indeg v`: the number of edges with final vertex `v` (p. 54). -/
noncomputable def indeg [Fintype E] (v : V) : ℕ := by
  classical exact #(univ.filter fun e => D.fin e = v)

/-- `D` is balanced: `indeg v = outdeg v` for every vertex `v` (p. 54). -/
def IsBalanced [Fintype E] : Prop := ∀ v, D.indeg v = D.outdeg v

/-- The vertex `v` is isolated: it is an endpoint of no edge, loops included (p. 54). -/
def IsIsolated (v : V) : Prop := ∀ e, D.init e ≠ v ∧ D.fin e ≠ v

/-- `D` is connected (p. 54): connected as an undirected graph, that is, the simple graph on `V`
in which `u ≠ v` are adjacent when some edge goes from `u` to `v` or from `v` to `u` is
connected. Like Mathlib's `SimpleGraph.Connected`, this includes `Nonempty V`. -/
def Connected : Prop :=
  (SimpleGraph.fromRel fun u v => ∃ e, D.init e = u ∧ D.fin e = v).Connected

/-- A tour (p. 54): a nonempty list `e₁, …, e_r` of DISTINCT edges with `fin eᵢ = init eᵢ₊₁`
for `i < r` and `fin e_r = init e₁`. -/
def IsTour (l : List E) : Prop :=
  ∃ h : l ≠ [], l.Nodup ∧ l.IsChain (fun a b => D.fin a = D.init b) ∧
    D.fin (l.getLast h) = D.init (l.head h)

/-- An Eulerian tour: a tour in which every edge of `D` occurs (p. 54). -/
def IsEulerianTour (l : List E) : Prop := D.IsTour l ∧ ∀ e, e ∈ l

/-- An Eulerian digraph: no vertex is isolated and there is an Eulerian tour (p. 54). -/
def IsEulerian : Prop := (∀ v, ¬ D.IsIsolated v) ∧ ∃ l, D.IsEulerianTour l

/-- `T ⊆ E` is an oriented spanning subtree of `D` with root `v` (pp. 55-56): from every vertex
`u` there is EXACTLY ONE walk to `v`, of any length (the empty walk when `u = v`), all of whose
edges lie in `T`. -/
def IsOrientedTree (T : Finset E) (v : V) : Prop :=
  ∀ u, ∃! p : Σ n, Fin n → E, D.IsWalk u v p.2 ∧ ∀ i, p.2 i ∈ T

/-- `τ(D, v)`: the number of oriented spanning subtrees of `D` with root `v` (p. 56). -/
noncomputable def numOrientedTrees [Fintype E] (v : V) : ℕ := by
  classical exact #(univ.filter fun T : Finset E => D.IsOrientedTree T v)

/-- `ε(D, e)`: the number of Eulerian tours of `D` whose first edge is `e` (p. 56). -/
noncomputable def numEulerianTours (e : E) : ℕ :=
  Set.ncard {l : List E | D.IsEulerianTour l ∧ l.head? = some e}

/-- `m_ij`: the number of edges from `i` to `j` (p. 57). -/
noncomputable def numEdges [Fintype E] (i j : V) : ℕ := by
  classical exact #(univ.filter fun e => D.init e = i ∧ D.fin e = j)

/-- The Laplacian `L(D)` (p. 57): `L_ij = -m_ij` for `i ≠ j` and `L_ii = outdeg i - m_ii`. -/
noncomputable def lapMatrix (R : Type*) [AddGroupWithOne R] [Fintype E] [DecidableEq V] :
    Matrix V V R :=
  fun i j => if i = j then (D.outdeg i : R) - D.numEdges i i else -(D.numEdges i j : R)

/-- `D` has no loops (p. 58). -/
def IsLoopless : Prop := ∀ e, D.init e ≠ D.fin e

/-- The reduced Laplacian `L₀(D, v)` (p. 58): `L(D)` with the row and the column of `v` deleted,
indexed by the vertices `u ≠ v`. -/
noncomputable def reducedLap (R : Type*) [AddGroupWithOne R] [Fintype E] [DecidableEq V] (v : V) :
    Matrix {u // u ≠ v} {u // u ≠ v} R :=
  (D.lapMatrix R).submatrix Subtype.val Subtype.val

end FinDigraph

/-- The eigenvalues of a complex square matrix, with multiplicity (p. 58): the multiset of roots
of its characteristic polynomial. -/
noncomputable def complexEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : Multiset ℂ :=
  M.charpoly.roots

/-- A finite undirected graph `G = (V, E, φ)` (p. 60, EC1 Appendix): `φ(e)` is the 2-element
multiset of endpoints of `e`; loops and multiple edges are allowed. -/
structure FinGraph (V E : Type*) where
  /-- The endpoints of an edge. -/
  ends : E → Sym2 V

namespace FinGraph

variable {V E : Type*} (G : FinGraph V E)

/-- `G` has no loops (p. 60). -/
def IsLoopless : Prop := ∀ e, ¬ (G.ends e).IsDiag

/-- `S_G(F)`: the simple graph on `V` in which `u ≠ w` are adjacent when some edge of `F` has
the ends `{u, w}` (p. 60). -/
def edgeSimpleGraph (F : Set E) : SimpleGraph V := SimpleGraph.fromEdgeSet (G.ends '' F)

/-- `G` is connected: `S_G(E)` is connected (nonempty, any two vertices joined by a walk). -/
def Connected : Prop := (G.edgeSimpleGraph Set.univ).Connected

/-- `deg x`: the number of edges incident to `x`, a loop counted once (p. 60). -/
noncomputable def degree [Fintype E] (x : V) : ℕ := by
  classical exact #(univ.filter fun e => x ∈ G.ends e)

/-- `m_uw`: the number of edges with the ends `{u, w}` (p. 60). -/
noncomputable def numEdges [Fintype E] (u w : V) : ℕ := by
  classical exact #(univ.filter fun e => G.ends e = s(u, w))

/-- The Laplacian `L(G)` (p. 60): `L_uw = -m_uw` for `u ≠ w` and `L_uu = deg u - m_uu`. -/
noncomputable def lapMatrix (R : Type*) [AddGroupWithOne R] [Fintype E] [DecidableEq V] :
    Matrix V V R :=
  fun i j => if i = j then (G.degree i : R) - G.numEdges i i else -(G.numEdges i j : R)

/-- `T ⊆ E` is (the edge set of) a spanning tree of `G` (p. 60): no loop, no two parallel
edges, and `S_G(T)` is a tree on all of `V`. -/
def IsSpanningTree (T : Finset E) : Prop :=
  (∀ e ∈ T, ¬ (G.ends e).IsDiag) ∧ Set.InjOn G.ends T ∧ (G.edgeSimpleGraph T).IsTree

/-- `c(G)`: the number of spanning trees, the complexity, of `G` (p. 60). -/
noncomputable def complexity [Fintype E] : ℕ := by
  classical exact #(univ.filter fun T : Finset E => G.IsSpanningTree T)

/-- The finite graph `G_H` of a simple graph `H`: its edges are the edges of `H`. -/
def ofSimpleGraph (H : SimpleGraph V) : FinGraph V H.edgeSet := ⟨Subtype.val⟩

end FinGraph

/-- `a` is a binary de Bruijn sequence of degree `n` (p. 62): `a` has length `2ⁿ`, and every
binary word `b` of length `n` occurs exactly once as a circular factor `a_i a_{i+1} ⋯ a_{i+n-1}`,
subscripts modulo `2ⁿ`. -/
def IsDeBruijnSeq (n : ℕ) (a : List Bool) : Prop :=
  a.length = 2 ^ n ∧ ∀ b : Fin n → Bool,
    ∃! i : Fin a.length, ∀ k : Fin n, a[(i.1 + k.1) % a.length]'(Nat.mod_lt _ i.pos) = b k

/-- The de Bruijn graph `D_n` (p. 63): vertices the binary words of length `n - 1`, edges the
binary words `a₁ ⋯ aₙ` of length `n`, from `a₁ ⋯ a_{n-1}` to `a₂ ⋯ aₙ`. -/
def deBruijnDigraph (n : ℕ) : FinDigraph (Fin (n - 1) → Bool) (Fin n → Bool) where
  init w i := w ⟨i, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩
  fin w i := w ⟨i + 1, Nat.add_lt_of_lt_sub i.2⟩

/-- `β(E)` (p. 63): the word of the last letters of the edge words `e₁, …, e_r` (for `n = 0`,
where an edge word is empty, the letter `false`). -/
def deBruijnWordOfTour {n : ℕ} (l : List (Fin n → Bool)) : List Bool :=
  l.map fun w => (List.ofFn w).getLastD false

/-- `B₀(n)`: the number of de Bruijn sequences of degree `n` beginning with `n` zeros (p. 65). -/
noncomputable def numDeBruijnZero (n : ℕ) : ℕ :=
  Set.ncard {a : List Bool | IsDeBruijnSeq n a ∧ a.take n = List.replicate n false}

/-- `B(n)`: the number of de Bruijn sequences of degree `n` (p. 65). -/
noncomputable def numDeBruijn (n : ℕ) : ℕ := Set.ncard {a : List Bool | IsDeBruijnSeq n a}

end DigraphOrientedTrees

/-! ## Chapter 6 -/

/-! ### Algebraic power series, the diagonal and series in noncommuting variables -/

section AlgebraicSeriesBasic

open PowerSeries Polynomial

/-! ### Algebraic power series (Section 6.1) -/

section Algebraic

variable {K : Type*} [Field K]

/-- A power series `η ∈ K[[x]]` is algebraic if `P₀(x) + P₁(x)η + ⋯ + P_d(x)η^d = 0` for some
polynomials `P₀, …, P_d ∈ K[x]`, not all `0` (Definition 6.1.1, (6.2)): `η` is algebraic over
`K[x]` for the inclusion `K[x] ⊆ K[[x]]`. -/
def IsAlgebraicSeries (η : K⟦X⟧) : Prop :=
  IsAlgebraic K[X] η

/-- The degree of an algebraic series `η`: the smallest positive integer `d` for which (6.2)
holds, i.e. the least positive `d` such that some nonzero `P ∈ K[x][y]` of degree at most `d` in
`y` has `P(x, η) = 0` (Definition 6.1.1). It is `0` when `η` is not algebraic. -/
noncomputable def algebraicDegree (η : K⟦X⟧) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ P : K[X][X], P ≠ 0 ∧ P.natDegree ≤ d ∧ aeval η P = 0}

end Algebraic

/-! ### Rational series in several variables and the diagonal (Section 6.3) -/

section Diagonal

/-- A power series `F ∈ K[[x₁, …, x_k]]` is rational if it lies in `K(x₁, …, x_k)`, i.e.
`F = P/Q` for polynomials `P`, `Q` with `Q ≠ 0`, written with the denominator cleared
(p. 179, "`F ∈ K[[s, t]] ∩ K(s, t)`"; p. 197, `K_rat[[X]] = K[[X]] ∩ K(X)`). -/
def IsRationalMvSeries {σ K : Type*} [Field K] (F : MvPowerSeries σ K) : Prop :=
  ∃ P Q : MvPolynomial σ K, Q ≠ 0 ∧ F * (Q : MvPowerSeries σ K) = P

/-- The diagonal `diag F = ∑ₙ f(n, n, …, n) xⁿ` of
`F = ∑ f(n₁, …, n_k) x₁^{n₁} ⋯ x_k^{n_k} ∈ K[[x₁, …, x_k]]` (Definition 6.3.1). -/
noncomputable def diag {σ R : Type*} [CommSemiring R] [Finite σ] (F : MvPowerSeries σ R) :
    R⟦X⟧ :=
  PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => n) F

end Diagonal

/-! ### Formal series in noncommuting variables (Section 6.5) -/

/-- A formal series in the alphabet `X` over `K` is a function `S : X* → K` on the free monoid
`X*`, written `S = ∑_{w ∈ X*} ⟨S, w⟩ w`; `NCPowerSeries X K` is `K⟨⟨X⟩⟩` (Definition 6.5.1). -/
def NCPowerSeries (X : Type*) (K : Type*) : Type _ := FreeMonoid X → K

namespace NCPowerSeries

open Finset Matrix

variable {X K : Type*}

/-- The `i`-th factorization `w = (w₁ ⋯ wᵢ)(wᵢ₊₁ ⋯ wₙ)` of a word. -/
def splitAt (w : FreeMonoid X) (i : Fin (w.length + 1)) : FreeMonoid X × FreeMonoid X :=
  (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i))

/-- Distinct cut positions give distinct factorizations of a word. -/
theorem splitAt_injective (w : FreeMonoid X) : Function.Injective (splitAt w) :=
  sorry

/-- The factorizations `w = uv` of a word `w`, a finite set with `|w| + 1` elements. -/
def splits (w : FreeMonoid X) : Finset (FreeMonoid X × FreeMonoid X) :=
  Finset.univ.map ⟨splitAt w, splitAt_injective w⟩

/-- A pair `(u, v)` is a factorization of `w` exactly when `u v = w`. -/
theorem mem_splits {w : FreeMonoid X} {p : FreeMonoid X × FreeMonoid X} :
    p ∈ splits w ↔ p.1 * p.2 = w :=
  sorry

/-- The empty word has the single factorization `1 = 1 · 1`. -/
theorem splits_one : splits (1 : FreeMonoid X) = {(1, 1)} :=
  sorry

noncomputable section

section Semiring

variable [Semiring K]

/-- `⟨S, w⟩`, the coefficient of the word `w` in the series `S` (Definition 6.5.1). -/
def coeff (w : FreeMonoid X) (S : NCPowerSeries X K) : K := S w

omit [Semiring K] in
/-- Two series with the same coefficients are equal. -/
@[ext]
theorem ext {S T : NCPowerSeries X K} (h : ∀ w, coeff w S = coeff w T) : S = T :=
  sorry

instance : AddCommMonoid (NCPowerSeries X K) :=
  inferInstanceAs (AddCommMonoid (FreeMonoid X → K))

open Classical in
/-- The identity `1` of `K⟨⟨X⟩⟩`: the empty word with coefficient `1`. -/
instance : One (NCPowerSeries X K) := ⟨fun w => if w = 1 then 1 else 0⟩

/-- The product `⟨ST, w⟩ = ∑_{uv = w} ⟨S, u⟩⟨T, v⟩` (p. 196). -/
instance : Mul (NCPowerSeries X K) :=
  ⟨fun S T w => ∑ p ∈ splits w, S p.1 * T p.2⟩

/-- The coefficient of `w` in `S T` is `∑_{w = u v} ⟨S, u⟩ ⟨T, v⟩`. -/
theorem coeff_mul (S T : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (S * T) = ∑ p ∈ splits w, coeff p.1 S * coeff p.2 T :=
  sorry

/-- Coefficients are additive: `⟨S + T, w⟩ = ⟨S, w⟩ + ⟨T, w⟩`. -/
theorem coeff_add (S T : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (S + T) = coeff w S + coeff w T :=
  sorry

/-- Every coefficient of the series `0` is `0`. -/
theorem coeff_zero (w : FreeMonoid X) : coeff w (0 : NCPowerSeries X K) = 0 :=
  sorry

open Classical in
/-- The series `1` has coefficient `1` at the empty word and `0` at every other word. -/
theorem coeff_one (w : FreeMonoid X) :
    coeff w (1 : NCPowerSeries X K) = if w = 1 then 1 else 0 :=
  sorry

/-- Multiplication of series is associative. -/
protected theorem mul_assoc (S T U : NCPowerSeries X K) : S * T * U = S * (T * U) :=
  sorry

/-- The series `1` is a left identity for multiplication. -/
protected theorem one_mul (S : NCPowerSeries X K) : 1 * S = S :=
  sorry

/-- The series `1` is a right identity for multiplication. -/
protected theorem mul_one (S : NCPowerSeries X K) : S * 1 = S :=
  sorry

/-- Multiplication distributes over addition from the left. -/
protected theorem mul_add (S T U : NCPowerSeries X K) : S * (T + U) = S * T + S * U :=
  sorry

/-- Multiplication distributes over addition from the right. -/
protected theorem add_mul (S T U : NCPowerSeries X K) : (S + T) * U = S * U + T * U :=
  sorry

/-- The series `0` times any series is `0`. -/
protected theorem zero_mul (S : NCPowerSeries X K) : 0 * S = 0 :=
  sorry

/-- Any series times the series `0` is `0`. -/
protected theorem mul_zero (S : NCPowerSeries X K) : S * 0 = 0 :=
  sorry

/-- `K⟨⟨X⟩⟩` is a (noncommutative) semiring under the sum and product of p. 196. -/
instance : Semiring (NCPowerSeries X K) where
  mul_assoc := NCPowerSeries.mul_assoc
  one_mul := NCPowerSeries.one_mul
  mul_one := NCPowerSeries.mul_one
  zero_mul := NCPowerSeries.zero_mul
  mul_zero := NCPowerSeries.mul_zero
  left_distrib := NCPowerSeries.mul_add
  right_distrib := NCPowerSeries.add_mul

/-- The constant term `⟨S, 1⟩` of a series, a ring homomorphism `K⟨⟨X⟩⟩ → K` (p. 195). -/
def constantCoeff : NCPowerSeries X K →+* K where
  toFun S := coeff 1 S
  map_one' := if_pos rfl
  map_mul' S T := by
    rw [coeff_mul, splits_one, Finset.sum_singleton]
  map_zero' := rfl
  map_add' _ _ := rfl

open Classical in
/-- The monomial `u` of a word `u ∈ X*`: coefficient `1` at `u` and `0` elsewhere (p. 195). -/
def ofWord (u : FreeMonoid X) : NCPowerSeries X K := fun w => if w = u then 1 else 0

/-- The series `x` of a letter `x ∈ X` (p. 195). -/
def ofLetter (x : X) : NCPowerSeries X K := ofWord (FreeMonoid.of x)

end Semiring

section CommRing

variable [CommRing K]

instance : AddCommGroup (NCPowerSeries X K) :=
  inferInstanceAs (AddCommGroup (FreeMonoid X → K))

/-- `K⟨⟨X⟩⟩` is a ring (p. 195). -/
instance : Ring (NCPowerSeries X K) :=
  { (inferInstance : Semiring (NCPowerSeries X K)),
    (inferInstance : AddCommGroup (NCPowerSeries X K)) with }

instance : Module K (NCPowerSeries X K) := inferInstanceAs (Module K (FreeMonoid X → K))

/-- Scalar multiplication acts on coefficients: `⟨c S, w⟩ = c ⟨S, w⟩`. -/
theorem coeff_smul (c : K) (S : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (c • S) = c * coeff w S :=
  sorry

/-- `K⟨⟨X⟩⟩` is a `K`-algebra (p. 195). -/
instance : Algebra K (NCPowerSeries X K) :=
  Algebra.ofModule
    (fun c S T => funext fun _ =>
      (Finset.sum_congr rfl fun p _ => mul_assoc c (S p.1) (T p.2)).trans
        (Finset.mul_sum _ _ c).symm)
    (fun c S T => funext fun _ =>
      (Finset.sum_congr rfl fun p _ => mul_left_comm (S p.1) c (T p.2)).trans
        (Finset.mul_sum _ _ c).symm)

/-- The polynomials `K⟨X⟩`: the series `S` that are finite sums `∑ ⟨S, w⟩ w`, a subalgebra of
`K⟨⟨X⟩⟩` (Definition 6.5.2(a)). -/
def polynomials : Subalgebra K (NCPowerSeries X K) where
  carrier := {S | (Function.support S).Finite}
  mul_mem' {S T} hS hT := by
    refine ((Set.Finite.prod hS hT).image fun p => p.1 * p.2).subset ?_
    intro w hw
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    exact ⟨p, ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩, mem_splits.mp hp⟩
  add_mem' {S T} hS hT := (hS.union hT).subset (Function.support_add S T)
  algebraMap_mem' c := by
    classical
    refine (Set.finite_singleton (1 : FreeMonoid X)).subset ?_
    intro w hw
    by_contra h
    apply hw
    change c * (if w = 1 then (1 : K) else 0) = 0
    rw [if_neg (by simpa using h), mul_zero]

/-- The rational series `K_rat⟨⟨X⟩⟩`: the smallest subalgebra of `K⟨⟨X⟩⟩` containing `K⟨X⟩`
such that `S⁻¹` belongs to it whenever `S` does and `S⁻¹` exists (Definition 6.5.2(b)). -/
def ratSubalgebra : Subalgebra K (NCPowerSeries X K) :=
  sInf {A | polynomials ≤ A ∧ ∀ S ∈ A, ∀ h : IsUnit S,
    ((h.unit⁻¹ : (NCPowerSeries X K)ˣ) : NCPowerSeries X K) ∈ A}

/-- `S` is a rational series: `S ∈ K_rat⟨⟨X⟩⟩` (Definition 6.5.2(b)). -/
def IsRational (S : NCPowerSeries X K) : Prop := S ∈ ratSubalgebra

/-- `S` is recognizable if for some `n ≥ 1` there are a monoid homomorphism
`μ : X* → K^{n × n}`, a row vector `λ` and a column vector `γ` with `⟨S, w⟩ = λ μ(w) γ` for all
`w ∈ X⁺ = X* \ {1}` (Definition 6.5.3, (6.41)). -/
def IsRecognizable (S : NCPowerSeries X K) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (μ : FreeMonoid X →* Matrix (Fin n) (Fin n) K) (l g : Fin n → K),
    ∀ w, w ≠ 1 → coeff w S = l ⬝ᵥ (μ w *ᵥ g)

/-! #### The abelianization `φ : K⟨⟨X⟩⟩ → K[[X]]` (p. 197) -/

open Classical in
/-- The words whose multiset of letters is `n`: the finitely many rearrangements of `n`. -/
def wordsWithContent (n : X →₀ ℕ) : Finset (FreeMonoid X) :=
  (Multiset.lists (Finsupp.toMultiset n)).toFinset.map
    ⟨FreeMonoid.ofList, FreeMonoid.ofList.injective⟩

/-- The abelianization `φ(S)` of `S`: the image of `S` when the letters are made to commute,
`[x^n] φ(S) = ∑ ⟨S, w⟩` over the words `w` with multiset of letters `n` (p. 197). -/
def abelianize (S : NCPowerSeries X K) : MvPowerSeries X K :=
  fun n => ∑ w ∈ wordsWithContent n, coeff w S

end CommRing

end

end NCPowerSeries

end AlgebraicSeriesBasic

/-! ### Algebraic and fractional series (Section 6.1) -/

section AlgebraicSeries

open PowerSeries Polynomial

open scoped RatFunc

variable (K : Type*) [Field K]

/-! ### Algebraic power series -/

/-- The ring `K_alg[[x]]` of algebraic power series over `K` (p. 159), defined as the power series
whose image in `K((x))` is algebraic over `K(x)`, i.e. as `K_alg((x)) ∩ K[[x]]` (6.4). -/
noncomputable def algebraicSeries : Subring K⟦X⟧ :=
  (algebraicClosure (RatFunc K) (LaurentSeries K)).toSubfield.toSubring.comap
    (HahnSeries.ofPowerSeries ℤ K)

/-! ### Fractional (Puiseux) series -/

/-- The order embedding `ℤ → ℚ`, `n ↦ n / N`. -/
def intDivNat (N : ℕ+) : ℤ →+ ℚ :=
  (AddMonoidHom.mulRight ((N : ℚ)⁻¹)).comp (Int.castAddHom ℚ)

variable {K} in
/-- The map `n ↦ n / N` is injective. -/
theorem intDivNat_injective (N : ℕ+) : Function.Injective (intDivNat N) :=
  sorry

variable {K} in
/-- The map `n ↦ n / N` preserves and reflects `≤`. -/
theorem intDivNat_le_iff (N : ℕ+) (a b : ℤ) : intDivNat N a ≤ intDivNat N b ↔ a ≤ b :=
  sorry

/-- The embedding `K((x)) → K((x^{1/N}))`, `∑ aₙ xⁿ ↦ ∑ aₙ x^{n/N}`, into the Hahn series
`HahnSeries ℚ K`. -/
noncomputable def laurentToRoot (N : ℕ+) : LaurentSeries K →+* HahnSeries ℚ K :=
  HahnSeries.embDomainRingHom (intDivNat N) (intDivNat_injective N) (intDivNat_le_iff N)

/-- The field `K^fra((x))` of fractional (Puiseux) series (p. 161): the series
`∑_{n ≥ n₀} aₙ x^{n/N}` with `N ∈ ℙ` depending on the series, i.e. the union of the images of
`K((x^{1/N}))`, `N ≥ 1`, in `HahnSeries ℚ K`. -/
noncomputable def puiseuxSubfield : Subfield (HahnSeries ℚ K) :=
  ⨆ N : ℕ+, (laurentToRoot K N).fieldRange

/-- `K^fra((x))` as a type. -/
abbrev PuiseuxSeries : Type _ := puiseuxSubfield K

/-- The embedding `K((x)) → K^fra((x))`, `∑ aₙ xⁿ ↦ ∑ aₙ x^{n/N}`. -/
noncomputable def laurentToPuiseux (N : ℕ+) : LaurentSeries K →+* PuiseuxSeries K :=
  (laurentToRoot K N).codRestrict (puiseuxSubfield K) fun f =>
    le_iSup (fun N => (laurentToRoot K N).fieldRange) N (RingHom.mem_fieldRange.2 ⟨f, rfl⟩)

noncomputable instance : Algebra (LaurentSeries K) (PuiseuxSeries K) :=
  (laurentToPuiseux K 1).toAlgebra

noncomputable instance : Algebra (RatFunc K) (PuiseuxSeries K) :=
  ((laurentToPuiseux K 1).comp (algebraMap (RatFunc K) (LaurentSeries K))).toAlgebra

instance : Module.IsTorsionFree (LaurentSeries K) (PuiseuxSeries K) :=
  DivisionSemiring.to_moduleIsTorsionFree

/-- The embedding `K[[x]] → K^fra((x))`. -/
noncomputable def powerSeriesToPuiseux : K⟦X⟧ →+* PuiseuxSeries K :=
  (laurentToPuiseux K 1).comp (HahnSeries.ofPowerSeries ℤ K)

variable {K}

/-- A fractional series is a fractional power series (p. 161) if it has no negative exponents;
these form `K^fra[[x]]`. -/
def IsFracPowerSeries (η : PuiseuxSeries K) : Prop :=
  ∀ q ∈ (η : HahnSeries ℚ K).support, 0 ≤ q

/-! ### Conjugates -/

/-- The rescaling `∑ aₙ xⁿ ↦ ∑ cⁿ aₙ xⁿ` of a Laurent series; transported along
`laurentToPuiseux K d`, with `c = ζʲ`, it is `∑ aₙ x^{n/d} ↦ ∑ aₙ ζ^{jn} x^{n/d}` (pp. 162-163). -/
noncomputable def laurentRescale (c : K) (f : LaurentSeries K) : LaurentSeries K where
  coeff n := c ^ n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun _ hn => right_ne_zero_of_mul hn

/-- The conjugates of the roots of `P ∈ K((x))[y]` (p. 162): the multiset of roots of `P` in
`K^fra((x))`, with multiplicity. -/
noncomputable def conjugates (P : (LaurentSeries K)[X]) : Multiset (PuiseuxSeries K) :=
  (P.map (algebraMap (LaurentSeries K) (PuiseuxSeries K))).roots

/-! ### Laurent series in several variables and `f(1, …, 1)` -/

variable (K) in
/-- The embedding `K(x)[x₁, …, x_k] → K(x)((x₁, …, x_k))` of polynomials into the Laurent series
in `x₁, …, x_k` with coefficients in `K(x)` (6.13), the latter being Mathlib's
`HahnSeries (Fin k → ℤ) (RatFunc K)`. -/
noncomputable def mvPolynomialToLaurent (k : ℕ) :
    MvPolynomial (Fin k) (RatFunc K) →+* HahnSeries (Fin k → ℤ) (RatFunc K) :=
  MvPolynomial.eval₂Hom HahnSeries.C fun i => HahnSeries.single (Pi.single i 1) 1

/-- For `y = f(x₁, …, x_k) = ∑_α c_α(x) x₁^{α₁} ⋯ x_k^{α_k} ∈ K(x)((x₁, …, x_k))`, `f(1, …, 1)` is
well defined and equal to `z ∈ K((x))` (pp. 167-168) if `∑_α c_α(x)` converges to `z` in the
topology of Section 1.1: the family `(c_α)_α` of Laurent series is summable with sum `z`. -/
def HasEvalOne {k : ℕ} (y : HahnSeries (Fin k → ℤ) (RatFunc K)) (z : LaurentSeries K) : Prop :=
  ∃ s : HahnSeries.SummableFamily ℤ K (Fin k → ℤ),
    (∀ α, s α = ((y.coeff α : RatFunc K) : LaurentSeries K)) ∧ s.hsum = z

end AlgebraicSeries

/-! ### Examples of algebraic series (Section 6.2) -/

section TreeSTrees

/-! ### Plane `S`-trees (pp. 168, 172) -/

/-- A plane `S`-tree (p. 168): a plane tree in which every vertex that is not an endpoint has its
degree (number of successors) in `S`; that is, no vertex has a degree `i ≥ 1` outside `S`. -/
def IsSTree (S : Set ℕ) (τ : PlaneTree) : Prop :=
  ∀ i, 1 ≤ i → i ∉ S → τ.typeCount i = 0

/-- The plane `S`-trees with `n` vertices and `m` endpoints (vertices of degree `0`): class (i) of
Proposition 6.2.1. -/
def sTrees (S : Set ℕ) (n m : ℕ) : Set PlaneTree :=
  {τ | IsSTree S τ ∧ τ.numVertices = n ∧ τ.typeCount 0 = m}

/-- `T_S(m, n)`, the number of plane `S`-trees with `n` vertices and `m` endpoints (p. 172). -/
noncomputable def numSTrees (S : Set ℕ) (m n : ℕ) : ℕ :=
  (sTrees S n m).ncard

/-- `T_S(n)`, the total number of plane `S`-trees with `n` vertices (p. 172). -/
noncomputable def numSTreesOfVertices (S : Set ℕ) (n : ℕ) : ℕ :=
  {τ : PlaneTree | IsSTree S τ ∧ τ.numVertices = n}.ncard

/-! ### The classes (ii)-(v) of Proposition 6.2.1 (p. 169) -/

/-- Class (ii) of Proposition 6.2.1: the sequences `i₁ i₂ ⋯ i_{n-1}` with each `i_j + 1 ∈ S` or
`i_j = -1`, exactly `m - 1` indices `j` with `i_j = -1`, `i₁ + ⋯ + i_j ≥ 0` for all `j`, and
`i₁ + ⋯ + i_{n-1} = 0`. -/
def stepSeqs (S : Set ℕ) (n m : ℕ) : Set (List ℤ) :=
  {l | l.length = n - 1 ∧ (∀ i ∈ l, i = -1 ∨ ∃ k ∈ S, i = (k : ℤ) - 1) ∧
    l.count (-1) = m - 1 ∧ (∀ j, 0 ≤ (l.take j).sum) ∧ l.sum = 0}

/-- The letters of a bracketed word: the letter `x` and the two parentheses. -/
inductive BracketLetter
  | x
  | lp
  | rp
  deriving DecidableEq

/-- `S`-bracketings (class (iii) of Proposition 6.2.1): a single letter `x` (no operation), or
`(W₁ W₂ ⋯ W_k)` for `S`-bracketings `W₁, …, W_k` and `k ∈ S` (one `k`-ary operation, contributing
one pair of parentheses). -/
inductive IsSBracketing (S : Set ℕ) : List BracketLetter → Prop
  | letter : IsSBracketing S [.x]
  | op (ws : List (List BracketLetter)) : ws.length ∈ S → (∀ w ∈ ws, IsSBracketing S w) →
      IsSBracketing S (.lp :: ws.flatten ++ [.rp])

/-- The `S`-bracketings of a word of length `m` subject to `n - m` operations: class (iii) of
Proposition 6.2.1. -/
def sBracketings (S : Set ℕ) (n m : ℕ) : Set (List BracketLetter) :=
  {w | IsSBracketing S w ∧ w.count .x = m ∧ w.count .lp = n - m}

/-- Class (iv) of Proposition 6.2.1: lattice paths, as lists of steps, from `(0, 0)` to
`(n - 1, 0)` with steps `(1, k)`, `k + 1 ∈ S` or `k = -1`, exactly `m - 1` steps `(1, -1)`, never
passing below the `x`-axis. -/
def lukPaths (S : Set ℕ) (n m : ℕ) : Set (List (ℤ × ℤ)) :=
  {p | (∀ s ∈ p, s.1 = 1 ∧ (s.2 = -1 ∨ ∃ k ∈ S, s.2 = (k : ℤ) - 1)) ∧
    p.count (1, -1) = m - 1 ∧ p.sum = ((n : ℤ) - 1, 0) ∧ ∀ j, 0 ≤ (p.take j).sum.2}

/-- Class (v) of Proposition 6.2.1: lattice paths, as lists of steps, from `(0, 0)` to
`(m - 1, m - 1)` with steps `(k, 0)`, `k + 1 ∈ S`, or `(0, 1)`, `n - 1` steps in all, never
passing above the line `x = y`. (The steps are axis-parallel, so it suffices that the lattice
points of the path lie on or below the line.) -/
def diagPaths (S : Set ℕ) (n m : ℕ) : Set (List (ℤ × ℤ)) :=
  {p | (∀ s ∈ p, s = (0, 1) ∨ ∃ k ∈ S, s = ((k : ℤ) - 1, 0)) ∧ p.length = n - 1 ∧
    p.sum = ((m : ℤ) - 1, (m : ℤ) - 1) ∧ ∀ j, (p.take j).sum.2 ≤ (p.take j).sum.1}

/-! ### Dissections of a convex polygon (class (vi) of Proposition 6.2.1, pp. 169-170) -/

/-- A diagonal `(i, j)` of the convex `(m + 1)`-gon with vertices `0, 1, …, m`: two vertices
`i < j ≤ m` that are not adjacent (`i + 1 < j` and `(i, j) ≠ (0, m)`). -/
def IsPolygonDiagonal (m : ℕ) (d : ℕ × ℕ) : Prop :=
  d.1 + 1 < d.2 ∧ d.2 ≤ m ∧ d ≠ (0, m)

/-- An edge of the convex `(m + 1)`-gon with vertices `0, 1, …, m`: `(i, i + 1)` with `i + 1 ≤ m`,
or the root edge `e₀ = (0, m)`. -/
def IsPolygonEdge (m : ℕ) (d : ℕ × ℕ) : Prop :=
  (d.1 + 1 = d.2 ∧ d.2 ≤ m) ∨ d = (0, m)

/-- Two chords `d = (a, b)`, `e = (c, d')` of a convex polygon, with `d` starting first, cross in
their interiors: `a < c < b < d'`. -/
def Crosses (d e : ℕ × ℕ) : Prop :=
  d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2

open scoped Classical in
/-- The number of sides of the region of a dissection `D` (a set of noncrossing diagonals) lying
directly below the chord `c = (a, b)`: the number of vertices `v ∈ [a, b]` not strictly inside a
chord `d ≠ c` of `D` with `a ≤ d.1` and `d.2 ≤ b`. -/
noncomputable def regionSides (D : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : ℕ :=
  ((Finset.Icc c.1 c.2).filter fun v =>
    ¬ ∃ d ∈ D, d ≠ c ∧ c.1 ≤ d.1 ∧ d.2 ≤ c.2 ∧ d.1 < v ∧ v < d.2).card

/-- A dissection of the convex `(m + 1)`-gon into `n - m` regions, each a `k`-gon with
`k - 1 ∈ S` (class (vi) of Proposition 6.2.1): a set `D` of pairwise noncrossing diagonals and,
for each chord `c` (an edge or a member of `D`), a number `μ c` of extra curved copies of `c`,
each bounding a `2`-gon. The straight regions are the regions directly below the chords of
`D ∪ {e₀}`; each is a `k`-gon with `k - 1 ∈ S`; 2-gons occur only if `1 ∈ S`; and there are
`#D + 1 + ∑ μ = n - m` regions in all. -/
def IsSDissection (S : Set ℕ) (n m : ℕ) (D : Finset (ℕ × ℕ)) (μ : ℕ × ℕ →₀ ℕ) : Prop :=
  (∀ d ∈ D, IsPolygonDiagonal m d) ∧ (∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) ∧
    (∀ c ∈ μ.support, c ∈ D ∨ IsPolygonEdge m c) ∧
    (∀ c ∈ insert (0, m) D, regionSides D c - 1 ∈ S) ∧ (μ ≠ 0 → 1 ∈ S) ∧
    D.card + 1 + μ.sum (fun _ r => r) = n - m

/-- The dissections of the convex `(m + 1)`-gon of class (vi) of Proposition 6.2.1. -/
def sDissections (S : Set ℕ) (n m : ℕ) : Set (Finset (ℕ × ℕ) × (ℕ × ℕ →₀ ℕ)) :=
  {p | IsSDissection S n m p.1 p.2}

/-! ### Catalan objects (Corollary 6.2.3, p. 173) -/

/-- Ballot sequences of length `2n` (Corollary 6.2.3(ii)): sequences `i₁ ⋯ i_{2n}` of `1`'s and
`-1`'s with `i₁ + ⋯ + i_j ≥ 0` for all `j` and `i₁ + ⋯ + i_{2n} = 0`. -/
def ballotSeqs (n : ℕ) : Set (List ℤ) :=
  {l | l.length = 2 * n ∧ (∀ i ∈ l, i = 1 ∨ i = -1) ∧ (∀ j, 0 ≤ (l.take j).sum) ∧ l.sum = 0}

/-- Dyck paths (Corollary 6.2.3(iv)): lattice paths, as lists of steps, from `(0, 0)` to
`(2n, 0)` with steps `(1, 1)` and `(1, -1)`, never passing below the `x`-axis. -/
def dyckPaths (n : ℕ) : Set (List (ℤ × ℤ)) :=
  {p | (∀ s ∈ p, s = (1, 1) ∨ s = (1, -1)) ∧ p.sum = (2 * (n : ℤ), 0) ∧
    ∀ j, 0 ≤ (p.take j).sum.2}

/-- Triangulations of the convex `(n + 2)`-gon with vertices `0, 1, …, n + 1` (Corollary
6.2.3(vi)): sets of `n - 1` pairwise noncrossing diagonals all of whose regions are triangles. -/
def polygonTriangulations (n : ℕ) : Set (Finset (ℕ × ℕ)) :=
  {D | (∀ d ∈ D, IsPolygonDiagonal (n + 1) d) ∧ (∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) ∧
    D.card = n - 1 ∧ ∀ c ∈ insert (0, n + 1) D, regionSides D c = 3}

/-! ### Generating functions (Proposition 6.2.4, p. 173) -/

open scoped Classical in
/-- The power series `∑_{j ∈ S} y^j` (p. 173); for a series `u` with zero constant term,
`∑_{j ∈ S} u^j` is its composition `(charSeries R S).subst u`. -/
noncomputable def charSeries (R : Type*) [CommRing R] (S : Set ℕ) : PowerSeries R :=
  PowerSeries.mk fun j => if j ∈ S then 1 else 0

/-- The generating function `u(t, x) = ∑_{n ≥ 0} ∑_{m ≥ 0} T_S(m, n) t^m x^n` of plane `S`-trees
(Proposition 6.2.4), with `t = X 0` and `x = X 1`. -/
noncomputable def treeBivariateGF (R : Type*) [CommRing R] (S : Set ℕ) :
    MvPowerSeries (Fin 2) R :=
  fun e => (numSTrees S (e 0) (e 1) : R)

end TreeSTrees

/-! ### Lattice paths in the plane (Section 6.3) -/

section LatticePathStepSets

/-- The number `N_S(m, n; l)` of `S`-paths of length `l` from `(0, 0)` to `(m, n)`: sequences
`σ = (v₁, …, v_l) ∈ S^l` with `v₁ + ⋯ + v_l = (m, n)` (p. 184). -/
noncomputable def numPaths (S : Set (ℕ × ℕ)) (m n l : ℕ) : ℕ :=
  {σ : Fin l → ℕ × ℕ | (∀ i, σ i ∈ S) ∧ ∑ i, σ i = (m, n)}.ncard

/-- The total number `N_S(m, n) = ∑_l N_S(m, n; l)` of `S`-paths from `(0, 0)` to `(m, n)`
(p. 184). The book defines it when `(0, 0) ∉ S`, where only finitely many terms are nonzero. -/
noncomputable def numPathsTotal (S : Set (ℕ × ℕ)) (m n : ℕ) : ℕ :=
  ∑ᶠ l, numPaths S m n l

/-- The generating function `F_S(s, t; z) = ∑_{m,n,l} N_S(m, n; l) sᵐ tⁿ zˡ`, a power series in
the variables `0 = s`, `1 = t`, `2 = z` (p. 184). -/
noncomputable def pathGF (S : Set (ℕ × ℕ)) : MvPowerSeries (Fin 3) ℤ :=
  fun e => numPaths S (e 0) (e 1) (e 2)

/-- The generating function `G_S(s, t) = ∑_{m,n} N_S(m, n) sᵐ tⁿ`, a power series in the
variables `0 = s`, `1 = t` (p. 184; the book writes it `F_S(s, t; 1)` when `(0, 0) ∉ S`). -/
noncomputable def pathTotalGF (S : Set (ℕ × ℕ)) : MvPowerSeries (Fin 2) ℤ :=
  fun e => numPathsTotal S (e 0) (e 1)


end LatticePathStepSets

/-! ### D-finite series and P-recursive functions (Section 6.4) -/

section AlgebraicSeriesDFinite

open PowerSeries Polynomial Filter
open scoped RatFunc

variable {K : Type*} [Field K]

/-! ### D-finite series (p. 187) -/

/-- The `K(x)`-subspace `K(x)u + K(x)u' + K(x)u'' + ⋯` of `K((x))` spanned by the derivatives
`u⁽ⁱ⁾` of `u ∈ K[[x]] ⊆ K((x))` (Proposition 6.4.1(i); written `V_u` on p. 192). -/
noncomputable def derivSpan (u : K⟦X⟧) : Submodule (RatFunc K) (LaurentSeries K) :=
  Submodule.span (RatFunc K)
    (Set.range fun i : ℕ => (HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[i] u) : LaurentSeries K))

/-- A power series `u ∈ K[[x]]` is D-finite (differentiably finite) if it satisfies a linear
differential equation `p_d(x)u⁽ᵈ⁾ + ⋯ + p₁(x)u' + p₀(x)u = 0` with polynomial coefficients
`pᵢ ∈ K[x]` and `p_d ≠ 0` ((6.31), condition (ii) of Proposition 6.4.1, p. 187). -/
def IsDFinite (u : K⟦X⟧) : Prop :=
  ∃ (d : ℕ) (p : Fin (d + 1) → K[X]), p (Fin.last d) ≠ 0 ∧
    ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u = 0

/-! ### P-recursive functions (p. 188) -/

/-- A function `f : ℕ → K` is P-recursive (polynomially recursive) if there are polynomials
`P₀, …, P_e ∈ K[n]` with `P_e ≠ 0` such that
`P_e(n)f(n + e) + P_{e-1}(n)f(n + e - 1) + ⋯ + P₀(n)f(n) = 0` for all `n ∈ ℕ` ((6.34),
p. 188). -/
def IsPRecursive (f : ℕ → K) : Prop :=
  ∃ (e : ℕ) (P : Fin (e + 1) → K[X]), P (Fin.last e) ≠ 0 ∧
    ∀ n : ℕ, ∑ i, (P i).eval (n : K) * f (n + i) = 0

end AlgebraicSeriesDFinite

/-! ### Algebraic formal series and noncommutative diagonals (Sections 6.6-6.7) -/

section NoncommutativeSeries

open NCPowerSeries

open scoped RatFunc

noncomputable section

section ProperSystems

variable {X K ι : Type*} [CommRing K]

/-- The substitution `p ↦ p(X, Z)_{zⱼ = Rⱼ}` of series `R₁, R₂, …` for the letters `zⱼ` of a
noncommutative polynomial in the alphabet `X ∪ Z` (here `X ⊕ ι`), the letters of `X` being kept
(p. 203, (6.49)): the `K`-algebra homomorphism `K⟨X ∪ Z⟩ → K⟨⟨X⟩⟩` with `x ↦ x` and `zⱼ ↦ Rⱼ`,
all `j` at once. -/
def substNC (R : ι → NCPowerSeries X K) :
    MonoidAlgebra K (FreeMonoid (X ⊕ ι)) →ₐ[K] NCPowerSeries X K :=
  MonoidAlgebra.lift K (NCPowerSeries X K) (FreeMonoid (X ⊕ ι))
    (FreeMonoid.lift (Sum.elim ofLetter R))

/-- A proper algebraic system `zᵢ = pᵢ`, given by the tuple `(pᵢ)` of polynomials
`pᵢ ∈ K⟨X ∪ Z⟩` (Definition 6.6.1): each `pᵢ` has no constant term, `⟨pᵢ, 1⟩ = 0`, and no linear
term in the unknowns, `⟨pᵢ, zⱼ⟩ = 0` for every `j`. The unknowns `zⱼ` are indexed by `ι`. -/
def IsProperAlgebraicSystem (p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))) : Prop :=
  ∀ i, (p i).coeff 1 = 0 ∧ ∀ j, (p i).coeff (FreeMonoid.of (Sum.inr j)) = 0

/-- A (strong) solution of the system `zᵢ = pᵢ`: a tuple `(Rᵢ)` of series with zero constant
terms such that `Rᵢ = pᵢ(X, Z)_{zⱼ = Rⱼ}` for every `i` ((6.49), p. 203). Each `Rᵢ` is a
component of the solution. -/
def IsAlgSystemSolution (p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι)))
    (R : ι → NCPowerSeries X K) : Prop :=
  ∀ i, constantCoeff (R i) = 0 ∧ R i = substNC R (p i)

/-- A series `S ∈ K⟨⟨X⟩⟩` is algebraic if `S - ⟨S, 1⟩` is a component of the solution of a proper
algebraic system `z₁ = p₁, …, zₙ = pₙ` (Definition 6.6.4(a)); these series form `K_alg⟨⟨X⟩⟩`. -/
def IsAlgebraicNC (S : NCPowerSeries X K) : Prop :=
  ∃ (n : ℕ) (p : Fin n → MonoidAlgebra K (FreeMonoid (X ⊕ Fin n))) (R : Fin n → NCPowerSeries X K)
    (i : Fin n), IsProperAlgebraicSystem p ∧ IsAlgSystemSolution p R ∧
      R i = S - algebraMap K (NCPowerSeries X K) (constantCoeff S)

end ProperSystems

namespace NCPowerSeries

variable {X K : Type*}

/-- The support `supp(S) = {w ∈ X* : ⟨S, w⟩ ≠ 0}` of a series, a language over `X`
(Definition 6.6.4(b)). Words are Mathlib's lists, as `Language X = Set (List X)`. -/
def support [Zero K] (S : NCPowerSeries X K) : Language X :=
  {l | coeff (FreeMonoid.ofList l) S ≠ 0}

open Classical in
/-- A language `L ⊆ X*` read as the series `∑_{w ∈ L} w` (p. 206). -/
def ofLanguage (K : Type*) [Zero K] [One K] (L : Language X) : NCPowerSeries X K :=
  fun w => if w.toList ∈ L then 1 else 0

/-- The Hadamard product `S ⊙ T = ∑_w ⟨S, w⟩⟨T, w⟩ w` of two series (p. 207). -/
def hadamard [Mul K] (S T : NCPowerSeries X K) : NCPowerSeries X K :=
  fun w => coeff w S * coeff w T

end NCPowerSeries

section Languages

variable {X : Type*}

/-- A language `L ⊆ X*` is rational if it is the support of a rational series over `K`
(Definition 6.6.4(b)). -/
def IsRationalLanguage (K : Type*) [CommRing K] (L : Language X) : Prop :=
  ∃ S : NCPowerSeries X K, S.IsRational ∧ S.support = L

/-- A language `L ⊆ X*` is algebraic if it is the support of an algebraic series over `K`
(Definition 6.6.4(b)). -/
def IsAlgebraicLanguage (K : Type*) [CommRing K] (L : Language X) : Prop :=
  ∃ S : NCPowerSeries X K, IsAlgebraicNC S ∧ S.support = L

end Languages

section FreeGroup

variable {α : Type*}

/-- The letters `x_a` (`Sum.inl a`) and `y_a` (`Sum.inr a`) of the alphabet `X ∪ Y` sent to the
free group on the `x_a`: `x_a ↦ x_a`, `y_a ↦ x_a⁻¹` (Example 6.6.8, p. 205). -/
def letterToFreeGroup : α ⊕ α → FreeGroup α :=
  Sum.elim FreeGroup.of fun a => (FreeGroup.of a)⁻¹

/-- The value `w(X, X⁻¹)` in the free group of a word `w` in the letters `x_a`, `y_a`, obtained by
replacing each `y_a` with `x_a⁻¹` (Example 6.6.8, p. 205; Section 6.7, p. 209). -/
def wordToFreeGroup : FreeMonoid (α ⊕ α) →* FreeGroup α :=
  FreeMonoid.lift letterToFreeGroup

/-- The language `Δ` of the words in `x_a`, `y_a` that reduce to the empty word under the relations
`x_a y_a = y_a x_a = 1`, i.e. whose image in the free group, after replacing each `y_a` with
`x_a⁻¹`, is the identity (Example 6.6.8, pp. 205-206). -/
def freeGroupIdentityLanguage (α : Type*) : Language (α ⊕ α) :=
  {l | wordToFreeGroup (FreeMonoid.ofList l) = 1}

end FreeGroup

section Specialization

variable {α K : Type*} [Field K]

/-- The words `w` in `x_a`, `y_a` with `w(X, X⁻¹) = u`, for a noncommutative Laurent monomial
`u` (an element of the free group): they contribute to the coefficient of `u` in `S(X, X⁻¹)`
(p. 209). -/
def wordsOver (u : FreeGroup α) : Type _ :=
  {w : FreeMonoid (α ⊕ α) // wordToFreeGroup w = u}

/-- For a series `S(x₁, …, x_k, y₁, …, y_k)` with coefficients in `K(t)` ((6.52)), the
specialization `S(X, X⁻¹)` is well defined if for every noncommutative Laurent monomial `u` the
coefficients `⟨S, w⟩ ∈ K(t) ⊆ K((t))` of the words `w` with `w(X, X⁻¹) = u` form a summable family
of Laurent series (convergence in the sense of Section 1.1); its sum is the coefficient
`[u]S(X, X⁻¹) ∈ K((t))` (p. 209). -/
def IsLaurentSpecializable (S : NCPowerSeries (α ⊕ α) (RatFunc K)) : Prop :=
  ∀ u : FreeGroup α, ∃ F : HahnSeries.SummableFamily ℤ K (wordsOver u),
    ∀ w, F w = algebraMap (RatFunc K) (LaurentSeries K) (coeff w.1 S)

end Specialization

end

end NoncommutativeSeries

/-! ## Chapter 7 -/

section CountingCompositions

open Finset

/-- The set `S_α = {a₁, a₁ + a₂, …, a₁ + ⋯ + a_{k-1}}` of partial sums of a composition
`α = (a₁, …, a_k)`. -/
def partialSumSet {n : ℕ} (c : Composition n) : Finset ℕ :=
  (range (c.length - 1)).image fun i => (c.blocks.take (i + 1)).sum

end CountingCompositions

section PermutationPatternAvoidance

open Finset

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A word `w` has a decreasing subsequence of length `k`: positions `i₁ < ⋯ < i_k` with
`w i₁ > ⋯ > w i_k`. -/
def HasDecreasingSubseq (w : Fin n → α) (k : ℕ) : Prop :=
  ∃ f : Fin k → Fin n, (∀ a b, a < b → f a < f b) ∧ ∀ a b, a < b → w (f b) < w (f a)

/-- Having a decreasing subsequence of length `k` is decidable. -/
instance (w : Fin n → α) (k : ℕ) : Decidable (HasDecreasingSubseq w k) := by
  unfold HasDecreasingSubseq; infer_instance

end PermutationPatternAvoidance

section Partition

open Finset Polynomial

/-- `p(n)`: the number of partitions of `n`. -/
def numPartitions (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

end Partition

section SymmetricFunction

open MvPowerSeries Finsupp Finset

/-! ### Two alphabets -/

/-- `Sum.inl : ℕ → ℕ ⊕ ℕ` has finite fibres, so `MvPowerSeries.rename Sum.inl` is defined. -/
instance instTendstoCofiniteSumInl : Filter.TendstoCofinite (Sum.inl : ℕ → ℕ ⊕ ℕ) :=
  Filter.tendstoCofinite_of_injective Sum.inl_injective

/-- `Sum.inr : ℕ → ℕ ⊕ ℕ` has finite fibres, so `MvPowerSeries.rename Sum.inr` is defined. -/
instance instTendstoCofiniteSumInr : Filter.TendstoCofinite (Sum.inr : ℕ → ℕ ⊕ ℕ) :=
  Filter.tendstoCofinite_of_injective Sum.inr_injective

noncomputable section

/-! ### The ring of symmetric functions (Section 7.1) -/

section Lambda

variable (R : Type*) [CommRing R]

/-- The series invariant under every permutation of the variables (p. 286). -/
def permInvariant : Subalgebra R (MvPowerSeries ℕ R) :=
  ⨅ σ : Equiv.Perm ℕ,
    AlgHom.equalizer ((renameEquiv R σ : MvPowerSeries ℕ R ≃ₐ[R] MvPowerSeries ℕ R) :
      MvPowerSeries ℕ R →ₐ[R] MvPowerSeries ℕ R) (AlgHom.id R _)

/-- `f` has degree at most `N`: every monomial of degree `> N` has coefficient `0`. -/
def DegreeLE (N : ℕ) (f : MvPowerSeries ℕ R) : Prop :=
  ∀ d : ℕ →₀ ℕ, N < d.degree → coeff d f = 0

/-- The series of bounded degree (p. 286). -/
def boundedDegree : Subalgebra R (MvPowerSeries ℕ R) where
  carrier := {f | ∃ N, DegreeLE R N f}
  mul_mem' := by
    classical
    rintro f g ⟨N, hf⟩ ⟨M, hg⟩
    refine ⟨N + M, fun d hd => ?_⟩
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hdeg : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
    by_cases h1 : N < p.1.degree
    · rw [hf _ h1, zero_mul]
    · rw [hg _ (Nat.lt_of_add_lt_add_left
        ((hd.trans_eq hdeg.symm).trans_le (Nat.add_le_add_right (not_lt.1 h1) _))), mul_zero]
  add_mem' := by
    rintro f g ⟨N, hf⟩ ⟨M, hg⟩
    refine ⟨max N M, fun d hd => ?_⟩
    rw [map_add, hf _ (lt_of_le_of_lt (le_max_left _ _) hd),
      hg _ (lt_of_le_of_lt (le_max_right _ _) hd), add_zero]
  algebraMap_mem' r := by
    refine ⟨0, fun d hd => ?_⟩
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      coeff_C, if_neg]
    rintro rfl
    rw [map_zero] at hd
    exact lt_irrefl 0 hd

/-- `Λ_R`, the ring of symmetric functions (p. 287): the bounded-degree series invariant under
every permutation of the variables. -/
def symmetricFunctions : Subalgebra R (MvPowerSeries ℕ R) :=
  permInvariant R ⊓ boundedDegree R

/-- The homogeneous series of degree `n`: the fixed points of `homogeneousComponent n`. -/
def homogeneousSeries (n : ℕ) : Submodule R (MvPowerSeries ℕ R) :=
  LinearMap.eqLocus LinearMap.id (homogeneousComponent n)

/-- `Λⁿ_R`, the symmetric functions homogeneous of degree `n` (p. 286). -/
def symmetricFunctionsDeg (n : ℕ) : Submodule R (MvPowerSeries ℕ R) :=
  Subalgebra.toSubmodule (symmetricFunctions R) ⊓ homogeneousSeries R n

end Lambda

/-! ### Partitions (Section 7.2) -/

section Partitions

/-- The exponent vector of `x^λ = x_1^{λ_1} x_2^{λ_2} ⋯`: variable `i` gets `λ_{i+1}`. -/
def partitionExp {n : ℕ} (μ : n.Partition) : ℕ →₀ ℕ :=
  Finsupp.onFinset (range (μ.parts.sort (· ≥ ·)).length) (partitionPart μ) fun i hi => by
    rw [mem_range]
    by_contra h
    exact hi (List.getD_eq_default _ _ (Nat.le_of_not_lt h))

/-- The Young diagram of a partition: its rows are the parts in decreasing order. -/
def youngDiagramOf {n : ℕ} (μ : n.Partition) : YoungDiagram :=
  YoungDiagram.ofRowLens (μ.parts.sort (· ≥ ·))
    (List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _))

/-- The dominance order on `Par(n)` (p. 288): `μ ≤ λ` iff `μ_1 + ⋯ + μ_i ≤ λ_1 + ⋯ + λ_i` for
every `i`. -/
def DominanceLE {n : ℕ} (μ l : n.Partition) : Prop :=
  ∀ i : ℕ, ∑ j ∈ range i, partitionPart μ j ≤ ∑ j ∈ range i, partitionPart l j

/-- The exponent vector of the squarefree monomial `x_1 x_2 ⋯ x_n`. -/
def onesExp (n : ℕ) : ℕ →₀ ℕ := ∑ i ∈ range n, single i 1

/-- The partition `⟨1ⁿ⟩` of `n`. -/
def onesPartition (n : ℕ) : n.Partition where
  parts := Multiset.replicate n 1
  parts_pos := by
    intro i hi
    rw [Multiset.eq_of_mem_replicate hi]
    exact Nat.one_pos
  parts_sum := by simp

end Partitions

/-! ### The bases `m_λ`, `e_λ`, `h_λ`, `p_λ` (Sections 7.3-7.7) -/

section Bases

variable (R : Type*) [CommRing R]

/-- The multiset of nonzero exponents of the monomial `x^d`. -/
def expMultiset (d : ℕ →₀ ℕ) : Multiset ℕ := d.support.val.map d

/-- The monomial symmetric function `m_λ` (p. 289): the sum of the monomials whose nonzero
exponents are the parts of `λ`. -/
def monomialSymm {n : ℕ} (μ : n.Partition) : MvPowerSeries ℕ R :=
  fun d => by classical exact if expMultiset d = μ.parts then 1 else 0

/-- The elementary symmetric function `e_n` ((7.2), p. 290): the sum of the squarefree
monomials of degree `n` (`e_0 = 1`). -/
def esymmFun (n : ℕ) : MvPowerSeries ℕ R :=
  fun d => by classical exact if d.degree = n ∧ ∀ i, d i ≤ 1 then 1 else 0

/-- `e_λ = e_{λ_1} e_{λ_2} ⋯` ((7.2), p. 290). -/
def esymmPartFun {n : ℕ} (μ : n.Partition) : MvPowerSeries ℕ R :=
  (μ.parts.map (esymmFun R)).prod

/-- The complete homogeneous symmetric function `h_n` ((7.6), p. 294): the sum of all monomials
of degree `n` (`h_0 = 1`). -/
def hsymmFun (n : ℕ) : MvPowerSeries ℕ R :=
  fun d => by classical exact if d.degree = n then 1 else 0

/-- `h_λ = h_{λ_1} h_{λ_2} ⋯` ((7.6), p. 294). -/
def hsymmPartFun {n : ℕ} (μ : n.Partition) : MvPowerSeries ℕ R :=
  (μ.parts.map (hsymmFun R)).prod

/-- The power sum `p_n = ∑ᵢ xᵢⁿ` for `n ≥ 1`, and `p_0 = m_∅ = 1` (p. 297). -/
def psumFun (n : ℕ) : MvPowerSeries ℕ R :=
  fun d => by
    classical exact
      if n = 0 then (if d = 0 then 1 else 0) else if ∃ i, d = single i n then 1 else 0

/-- `p_λ = p_{λ_1} p_{λ_2} ⋯` (p. 297). -/
def psumPartFun {n : ℕ} (μ : n.Partition) : MvPowerSeries ℕ R :=
  (μ.parts.map (psumFun R)).prod

/-- `h_k` for an integer index, with `h_k = 0` for `k < 0`, as in (7.68). -/
def hsymmInt (k : ℤ) : MvPowerSeries ℕ R := if k < 0 then 0 else hsymmFun R k.toNat

/-- `e_k` for an integer index, with `e_k = 0` for `k < 0`, as in (7.70). -/
def esymmInt (k : ℤ) : MvPowerSeries ℕ R := if k < 0 then 0 else esymmFun R k.toNat

end Bases

/-! ### `ℕ`-matrices and the Cauchy kernels (Sections 7.4-7.5) -/

section Matrices

/-- `row(A)` (p. 290): `i ↦ ∑_j A (i, j)`, a weak composition. -/
def rowSums (A : ℕ × ℕ →₀ ℕ) : ℕ →₀ ℕ := A.mapDomain Prod.fst

/-- `col(A)` (p. 290): `j ↦ ∑_i A (i, j)`, a weak composition. -/
def colSums (A : ℕ × ℕ →₀ ℕ) : ℕ →₀ ℕ := A.mapDomain Prod.snd

/-- A `(0,1)`-matrix (p. 290): every entry is `0` or `1`. -/
def IsZeroOneMatrix (A : ℕ × ℕ →₀ ℕ) : Prop := ∀ p, A p ≤ 1

/-- `M_{αβ}` (Proposition 7.4.1, p. 290): the number of `(0,1)`-matrices `A` with
`row(A) = α` and `col(A) = β`. -/
def zeroOneMatrixCount (a b : ℕ →₀ ℕ) : ℕ :=
  Nat.card {A : ℕ × ℕ →₀ ℕ // IsZeroOneMatrix A ∧ rowSums A = a ∧ colSums A = b}

/-- `N_{αβ}` (Proposition 7.5.1, p. 294): the number of `ℕ`-matrices `A` with `row(A) = α` and
`col(A) = β`. -/
def natMatrixCount (a b : ℕ →₀ ℕ) : ℕ :=
  Nat.card {A : ℕ × ℕ →₀ ℕ // rowSums A = a ∧ colSums A = b}

variable (R : Type*) [CommRing R]

/-- `f ↦ f(x)`: a series in the `x`-alphabet of `MvPowerSeries (ℕ ⊕ ℕ) R`. -/
def xVars : MvPowerSeries ℕ R →ₐ[R] MvPowerSeries (ℕ ⊕ ℕ) R := rename Sum.inl

/-- `f ↦ f(y)`: a series in the `y`-alphabet of `MvPowerSeries (ℕ ⊕ ℕ) R`. -/
def yVars : MvPowerSeries ℕ R →ₐ[R] MvPowerSeries (ℕ ⊕ ℕ) R := rename Sum.inr

/-- The Cauchy kernel `∏_{i,j} (1 - x_i y_j)⁻¹` ((7.9), p. 296), coefficientwise: the
coefficient of `x^a y^b` is `N_{ab}`. -/
def cauchyKernel : MvPowerSeries (ℕ ⊕ ℕ) R :=
  fun d => (natMatrixCount (sumFinsuppEquivProdFinsupp d).1 (sumFinsuppEquivProdFinsupp d).2 : R)

/-- The dual Cauchy kernel `∏_{i,j} (1 + x_i y_j)` ((7.4), p. 292), coefficientwise: the
coefficient of `x^a y^b` is `M_{ab}`. -/
def dualCauchyKernel : MvPowerSeries (ℕ ⊕ ℕ) R :=
  fun d =>
    (zeroOneMatrixCount (sumFinsuppEquivProdFinsupp d).1 (sumFinsuppEquivProdFinsupp d).2 : R)

end Matrices

/-! ### `z_λ` and `ε_λ` (Section 7.7) -/

section PartitionNumbers

/-- `z_λ = 1^{m_1} m_1! 2^{m_2} m_2! ⋯` ((7.17), p. 298), `m_i` the multiplicity of `i` in `λ`. -/
def zee {n : ℕ} (μ : n.Partition) : ℕ :=
  ∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i * (μ.parts.count i).factorial

/-- `ε_λ = (-1)^{m_2 + m_4 + ⋯}` ((7.19), p. 299): the parity of the number of even parts. -/
def partitionSign {n : ℕ} (μ : n.Partition) : ℤ :=
  (-1) ^ (μ.parts.filter Even).card

end PartitionNumbers

/-! ### Coordinates, `ω` and the scalar product (Sections 7.6, 7.9) -/

section Coordinates

variable (R : Type*) [CommRing R]

/-- The transition matrix from a family `b` indexed by `Par(n)` to the `m_μ`: entry `(λ, μ)` is
the coefficient of `x^μ` in `b_λ`. -/
def monomialTransition {n : ℕ} (b : n.Partition → MvPowerSeries ℕ R) :
    Matrix n.Partition n.Partition R :=
  fun lam μ => coeff (partitionExp μ) (b lam)

/-- The coordinates of (the degree-`n` part of) `f` in the family `b`: the `m`-coordinates of
`f` times the inverse of the transition matrix. Mathlib's `Matrix.inv` is total, so no
invertibility hypothesis is needed to define it; when `b` is a basis of `Λⁿ_R` these are the
coordinates of `f` in `b`. -/
def basisCoord {n : ℕ} (b : n.Partition → MvPowerSeries ℕ R) (f : MvPowerSeries ℕ R)
    (lam : n.Partition) : R :=
  ∑ μ : n.Partition, coeff (partitionExp μ) f * (monomialTransition R b)⁻¹ μ lam

/-- The involution `ω` (p. 296), `ω(e_λ) = h_λ` extended linearly: the coefficient of `x^d` in
`ω f` is `∑_{λ ⊢ |d|} c_λ [x^d] h_λ`, where `c` are the coordinates of the degree-`|d|` part of
`f` in the basis `e_λ`. -/
def omegaInvolution : MvPowerSeries ℕ R →ₗ[R] MvPowerSeries ℕ R where
  toFun f := fun d => ∑ lam : d.degree.Partition,
    basisCoord R (esymmPartFun R) f lam * coeff d (hsymmPartFun R lam)
  map_add' f g := by
    funext d
    simp only [basisCoord, map_add, add_mul, Finset.sum_add_distrib]
    rfl
  map_smul' r f := by
    funext d
    change _ = r * ∑ lam : d.degree.Partition,
      basisCoord R (esymmPartFun R) f lam * coeff d (hsymmPartFun R lam)
    simp only [basisCoord, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- The Gram matrix `(⟨h_λ, h_μ⟩) = (N_{λμ})` on `Par(n)`: entry `(λ, μ)` is the coefficient of
`x^λ` in `h_μ`, the transpose of the transition matrix of the `h_μ`. -/
def hallGram (n : ℕ) : Matrix n.Partition n.Partition R :=
  (monomialTransition R fun μ : n.Partition => hsymmPartFun R μ).transpose

/-- The degree-`n` part of the scalar product:
`⟨f, g⟩ₙ = ∑_{λ, μ ⊢ n} [x^λ]f · (N⁻¹)_{λμ} · [x^μ]g`. -/
def hallInnerDeg (n : ℕ) : LinearMap.BilinForm R (MvPowerSeries ℕ R) :=
  ∑ lam : n.Partition, ∑ μ : n.Partition, ((hallGram R n)⁻¹ lam μ) •
    (LinearMap.mul R R).compl₁₂ (coeff (partitionExp lam)) (coeff (partitionExp μ))

/-- The scalar product `⟨f, g⟩` of Section 7.9 ((7.30), p. 306), for which `m_λ` and `h_μ` are
dual bases: the sum of the degree parts (finite on `Λ`; `∑ᶠ` is `0` when infinitely many
parts are nonzero). -/
def hallInner (f g : MvPowerSeries ℕ R) : R := ∑ᶠ n, hallInnerDeg R n f g

/-- Two families indexed by partitions are dual bases (p. 306): `⟨u_λ, v_μ⟩ = δ_{λμ}`. -/
def AreDualFamilies (u v : ∀ n : ℕ, n.Partition → MvPowerSeries ℕ R) : Prop :=
  ∀ n (lam μ : n.Partition), hallInner R (u n lam) (v n μ) = if lam = μ then 1 else 0

end Coordinates

/-! ### Specializations (Sections 7.5, 7.8) -/

section Specializations

variable (R : Type*) [CommRing R]

/-- `r_n(f) = f(x_1, …, x_n, 0, 0, …)` (p. 302), in power series in `n` variables. -/
def restrictVars (n : ℕ) : MvPowerSeries ℕ R →ₐ[R] MvPowerSeries (Fin n) R :=
  killCompl Fin.valEmbedding

/-- The stable principal specialization `ps(f) = f(1, q, q², …)` ((7.24), p. 302),
coefficientwise; on bounded-degree series each coefficient is a finite sum. -/
def principalSpecialization (f : MvPowerSeries ℕ R) : PowerSeries R :=
  PowerSeries.mk fun k => ∑ᶠ d : ℕ →₀ ℕ, if (d.sum fun i e => i * e) = k then coeff d f else 0

/-- The principal specialization `ps_n(f) = f(1, q, …, q^{n-1})` (p. 302), a polynomial on
bounded-degree series (`0` by the convention of `∑ᶠ` when infinitely many terms survive). -/
def principalSpecializationFin (n : ℕ) (f : MvPowerSeries ℕ R) : Polynomial R :=
  ∑ᶠ d : ℕ →₀ ℕ,
    if ∀ i ∈ d.support, i < n then Polynomial.monomial (d.sum fun i e => i * e) (coeff d f)
    else 0

/-- `f(1ⁿ)` ((7.8), p. 295): `x_1 = ⋯ = x_n = 1`, `x_{n+1} = ⋯ = 0`; it is `ps_n(f)` at
`q = 1` (`ps¹_n`, p. 303). -/
def evalOnes (n : ℕ) (f : MvPowerSeries ℕ R) : R :=
  (principalSpecializationFin R n f).eval 1

/-- The exponential specialization `ex` (p. 304), `ex(p_1) = t`, `ex(p_n) = 0` for `n ≥ 2`,
extended multiplicatively and linearly: `ex(f) = ∑_n c_{⟨1ⁿ⟩} tⁿ`, `c` the `p`-coordinates of
the degree-`n` part of `f`. -/
def expSpecialization (f : MvPowerSeries ℕ ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => basisCoord ℚ (psumPartFun ℚ) f (onesPartition n)

/-- The `q`-exponential specialization `ex_q` (p. 305), `ex_q(h_n) = tⁿ/(n)!` extended
multiplicatively and linearly, with values in `ℚ[[q]][[t]]` (outer variable `t`). -/
def qExpSpecialization (f : MvPowerSeries ℕ ℚ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun n => ∑ lam : n.Partition,
    PowerSeries.C (basisCoord ℚ (hsymmPartFun ℚ) f lam) *
      ((lam.parts.map fun i => ((qFactorial ℚ i : Polynomial ℚ) : PowerSeries ℚ)).prod)⁻¹

end Specializations

/-! ### Tableaux, Schur functions and Kostka numbers (Section 7.10) -/

section Tableaux

/-- The type of a tableau (p. 309): `k ↦ #{cells with entry k}`. -/
def tabContent {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (k : ℕ) : ℕ :=
  (μ.cells.filter fun c => T c.1 c.2 = k).card

/-- The Kostka number `K_{λα}` (p. 311): the number of SSYT of shape `λ` and type `α`. -/
def kostka (lam : YoungDiagram) (α : ℕ →₀ ℕ) : ℕ :=
  Nat.card {T : SemistandardYoungTableau lam // ∀ k, tabContent T k = α k}

/-- The Schur function `s_λ = ∑_T x^T` (Definition 7.10.1), over the SSYT of shape `λ`:
the coefficient of `x^α` is `K_{λα}`. -/
def schurFun (R : Type*) [CommRing R] (lam : YoungDiagram) : MvPowerSeries ℕ R :=
  fun d => (kostka lam d : R)

/-- A semistandard tableau of skew shape `λ/μ` (p. 309), entries in `ℕ`: weakly increasing
along rows and strictly increasing down columns on the cells of `λ` not in `μ`, and `0`
elsewhere. The field `inner_le` makes the type empty unless `μ ⊆ λ`, so `s_{λ/μ} = 0` and
`K_{λ/μ, α} = 0` when `μ ⊄ λ` (the convention of p. 337). -/
structure SkewSemistandardYoungTableau (lam μ : YoungDiagram) where
  /-- `λ/μ` is a skew shape. -/
  inner_le : μ ≤ lam
  /-- `entry i j` is the entry in row `i`, column `j`. -/
  entry : ℕ → ℕ → ℕ
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ lam → (i, j₁) ∉ μ → entry i j₁ ≤ entry i j₂
  col_strict' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ lam → (i₁, j) ∉ μ → entry i₁ j < entry i₂ j
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ lam ∨ (i, j) ∈ μ → entry i j = 0

namespace SkewSemistandardYoungTableau

variable {lam μ : YoungDiagram}

instance instFunLike : FunLike (SkewSemistandardYoungTableau lam μ) ℕ (ℕ → ℕ) where
  coe := entry
  coe_injective T T' h := by
    cases T
    cases T'
    congr

/-- The type of a skew tableau (p. 309): `k ↦ #{cells of λ/μ with entry k}`. -/
def content (T : SkewSemistandardYoungTableau lam μ) (k : ℕ) : ℕ :=
  ((lam.cells \ μ.cells).filter fun c => T c.1 c.2 = k).card

end SkewSemistandardYoungTableau

/-- The skew Kostka number `K_{λ/μ, α}` (p. 311): the number of SSYT of shape `λ/μ` and type
`α`; it is `0` unless `μ ⊆ λ`. -/
def skewKostka (lam μ : YoungDiagram) (α : ℕ →₀ ℕ) : ℕ :=
  Nat.card {T : SkewSemistandardYoungTableau lam μ // ∀ k, T.content k = α k}

/-- The skew Schur function `s_{λ/μ} = ∑_T x^T` (Definition 7.10.1), over the SSYT of shape
`λ/μ`: the coefficient of `x^α` is `K_{λ/μ, α}`; it is `0` unless `μ ⊆ λ`. -/
def skewSchurFun (R : Type*) [CommRing R] (lam μ : YoungDiagram) : MvPowerSeries ℕ R :=
  fun d => (skewKostka lam μ d : R)

/-- A reverse SSYT (column-strict plane partition) of skew shape `λ/μ` (p. 314), entries in `ℕ`:
weakly decreasing along rows and strictly decreasing down columns on the cells of `λ/μ`, and `0`
elsewhere; the type is empty unless `μ ⊆ λ`. -/
structure SkewReverseTableau (lam μ : YoungDiagram) where
  /-- `λ/μ` is a skew shape. -/
  inner_le : μ ≤ lam
  /-- `entry i j` is the entry in row `i`, column `j`. -/
  entry : ℕ → ℕ → ℕ
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ lam → (i, j₁) ∉ μ → entry i j₂ ≤ entry i j₁
  col_strict' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ lam → (i₁, j) ∉ μ → entry i₂ j < entry i₁ j
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ lam ∨ (i, j) ∈ μ → entry i j = 0

/-- The type of a reverse SSYT: `k ↦ #{cells of λ/μ with entry k}`. -/
def SkewReverseTableau.content {lam μ : YoungDiagram} (T : SkewReverseTableau lam μ) (k : ℕ) :
    ℕ :=
  ((lam.cells \ μ.cells).filter fun c => T.entry c.1 c.2 = k).card

/-- `K̂_{λ/μ, α}` (p. 314): the number of reverse SSYT of shape `λ/μ` and type `α`. -/
def reverseKostka (lam μ : YoungDiagram) (α : ℕ →₀ ℕ) : ℕ :=
  Nat.card {T : SkewReverseTableau lam μ // ∀ k, T.content k = α k}

/-- A standard Young tableau (p. 312): an SSYT of shape `λ` and type `1ⁿ`, `n = |λ|`, i.e. with
entries `0, …, n - 1` (the book's `1, …, n`), each once. -/
def IsStandardTableau {lam : YoungDiagram} (T : SemistandardYoungTableau lam) : Prop :=
  ∀ k, tabContent T k = onesExp lam.cells.card k

/-- The standard Young tableaux of shape `λ` (p. 312). -/
abbrev StandardYoungTableau (lam : YoungDiagram) : Type :=
  {T : SemistandardYoungTableau lam // IsStandardTableau T}

/-- `f^λ`, the number of standard Young tableaux of shape `λ` (p. 312). -/
def numSYT (lam : YoungDiagram) : ℕ := Nat.card (StandardYoungTableau lam)

/-- `f^{λ/μ} = K_{λ/μ, 1^N}`, `N = |λ/μ|`, the number of standard tableaux of shape `λ/μ`
(p. 313). -/
def numSkewSYT (lam μ : YoungDiagram) : ℕ :=
  skewKostka lam μ (onesExp (lam.cells \ μ.cells).card)

/-- The descent set `D(T)` of a standard tableau (p. 361), `1`-based as `descentSet`: the `i`
such that `i + 1` lies in a lower row than `i` (in our entries, `i` lower than `i - 1`). -/
def sytDescentSet {lam : YoungDiagram} (T : StandardYoungTableau lam) : Finset ℕ :=
  (range lam.cells.card).filter fun i => 1 ≤ i ∧
    ∃ c ∈ lam.cells, ∃ d ∈ lam.cells, T.1 c.1 c.2 + 1 = i ∧ T.1 d.1 d.2 = i ∧ c.1 < d.1

/-- The Littlewood-Richardson coefficient `c^λ_{μν} = ⟨s_λ, s_μ s_ν⟩` ((7.64), p. 338). -/
def lrCoeff (lam μ ν : YoungDiagram) : ℚ :=
  hallInner ℚ (schurFun ℚ lam) (schurFun ℚ μ * schurFun ℚ ν)

end Tableaux

/-! ### Hook lengths, contents and `b(λ)` (Section 7.21) -/

section Hooks

/-- The hook length `h(u) = λ_i + λ'_j - i - j + 1` of a cell `u = (i, j)` (p. 373), in
`0`-indexed form: arm `+` leg `+ 1` (meaningful for `u ∈ λ`). -/
def hookLength (μ : YoungDiagram) (u : ℕ × ℕ) : ℕ :=
  μ.rowLen u.1 - u.2 + (μ.colLen u.2 - u.1) - 1

/-- The content `c(u) = j - i` of a cell `u = (i, j)` (p. 373). -/
def cellContent (u : ℕ × ℕ) : ℤ := (u.2 : ℤ) - u.1

/-- `b(λ) = ∑ (i - 1) λ_i` ((7.103), p. 374): the sum of the `0`-indexed row indices of the
cells. -/
def rowIndexSum (μ : YoungDiagram) : ℕ := ∑ u ∈ μ.cells, u.1

end Hooks

/-! ### Alternants (Section 7.15) -/

section Alternant

variable (R : Type*) [CommRing R]

/-- The alternant `a_α = ∑_{w ∈ 𝔖_n} ε_w w(x^α)` ((7.53), p. 334) in `n` variables, for any
exponent vector `α`. -/
def alternant {n : ℕ} (α : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  ∑ w : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign w : ℤ) : R) • MvPolynomial.monomial (equivFunOnFinite.symm (α ∘ w)) 1

/-- The staircase exponent `δ = δ_n = (n - 1, n - 2, …, 1, 0)` of Section 7.15 (p. 334), so that
`a_δ` is the Vandermonde determinant. -/
def staircase (n : ℕ) : Fin n → ℕ := fun i => n - 1 - i

/-- The Schur polynomial `s_λ(x_1, …, x_n)` (Section 7.15): `s_λ` with `x_i = 0` for `i > n`,
as a polynomial (the restriction of the homogeneous series `s_λ` truncated above its degree
`|λ|`). -/
def schurPoly (n : ℕ) (lam : YoungDiagram) : MvPolynomial (Fin n) R :=
  MvPowerSeries.truncTotal (lam.cells.card + 1) (restrictVars R n (schurFun R lam))

end Alternant

/-! ### `q`-factorials `[k]! = (1 - q)(1 - q²) ⋯ (1 - q^k)` (Sections 7.19-7.23) -/

/-- `[k]!_x = [1]_x [2]_x ⋯ [k]_x` with `[i]_x = 1 - x^i` (p. 385; also the denominators
`(1 - q)(1 - q²) ⋯ (1 - qⁿ)` of 7.19 and 7.21), for an element `x` of any commutative ring. -/
def bracketFactorial {A : Type*} [CommRing A] (x : A) (k : ℕ) : A :=
  ∏ i ∈ range k, (1 - x ^ (i + 1))

/-! ### Quasisymmetric functions (Section 7.19) -/

section QSym

variable (R : Type*) [CommRing R]

/-- The nonzero exponents of `x^d`, read in increasing order of the variables. -/
def expSeq (d : ℕ →₀ ℕ) : List ℕ := (d.support.sort (· ≤ ·)).map d

/-- `f` is quasisymmetric (p. 356): `[x_{i₁}^{a₁} ⋯ x_{i_k}^{a_k}] f` depends only on
`(a₁, …, a_k)` for `i₁ < ⋯ < i_k`. -/
def IsQuasisymmetric (f : MvPowerSeries ℕ R) : Prop :=
  ∀ d e : ℕ →₀ ℕ, expSeq d = expSeq e → coeff d f = coeff e f

/-- `co(S) = (s₁, s₂ - s₁, …, n - s_{k-1})` for `S = {s₁ < ⋯ < s_{k-1}} ⊆ [n-1]` (p. 356);
elements of `S` outside `[n-1]` are ignored. -/
def compOfSet (n : ℕ) (S : Finset ℕ) : Composition n :=
  CompositionAsSet.toComposition
    { boundaries := univ.filter fun i : Fin n.succ => (i : ℕ) = 0 ∨ (i : ℕ) = n ∨ (i : ℕ) ∈ S
      zero_mem := by simp
      getLast_mem := by simp }

/-- The monomial quasisymmetric function `M_α = ∑_{i₁ < ⋯ < i_k} x_{i₁}^{α₁} ⋯ x_{i_k}^{α_k}`
((7.87), p. 357). -/
def monomialQSym {n : ℕ} (α : Composition n) : MvPowerSeries ℕ R :=
  fun d => if expSeq d = α.blocks then 1 else 0

/-- The exponent of `x^f = ∏_t x_{f(t)}`: `k ↦ #f⁻¹(k)`. -/
def funContent {X : Type*} [Fintype X] (f : X → ℕ) : ℕ →₀ ℕ := ∑ t, single (f t) 1

/-- The fundamental quasisymmetric function `L_α = ∑ x_{i₁} ⋯ x_{iₙ}` over `i₁ ≤ ⋯ ≤ iₙ` with
`i_j < i_{j+1}` for `j ∈ S_α` ((7.89), p. 357), coefficientwise. -/
def fundamentalQSym {n : ℕ} (α : Composition n) : MvPowerSeries ℕ R :=
  fun d => (Nat.card {i : Fin n → ℕ // (Monotone i ∧
    ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b) ∧
      funContent i = d} : R)

/-- `co(w) = co(D(w))` for `w ∈ 𝔖_n` (p. 356): the composition of `n` whose partial sums are the
descent set `D(w)` (`1`-based, Chapter 1's `descentSet`). -/
def descentComp {n : ℕ} (w : Equiv.Perm (Fin n)) : Composition n :=
  compOfSet n (descentSet ⇑w)

end QSym

/-! ### Border strips (Section 7.17) -/

section BorderStrips

/-- Two cells share an edge. -/
def CellAdj (c d : ℕ × ℕ) : Prop :=
  (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) ∨ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1))

/-- A set of cells is connected (p. 345): any two of its cells are joined by a path of
edge-adjacent cells of the set (squares touching at a corner do not connect it). -/
def IsConnectedCells (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ c ∈ S, ∀ d ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ CellAdj a b) c d

/-- No `2 × 2` square of cells. -/
def HasNoTwoByTwo (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j : ℕ, ¬ ((i, j) ∈ S ∧ (i, j + 1) ∈ S ∧ (i + 1, j) ∈ S ∧ (i + 1, j + 1) ∈ S)

/-- A border strip as a set of cells (p. 345): connected, with no `2 × 2` square; the empty set
is allowed (the empty border strip, p. 347). -/
def IsBorderStripCells (S : Finset (ℕ × ℕ)) : Prop := IsConnectedCells S ∧ HasNoTwoByTwo S

/-- `λ/μ` is a (possibly empty) border strip (p. 345). -/
def IsBorderStrip (lam μ : YoungDiagram) : Prop :=
  μ ≤ lam ∧ IsBorderStripCells (lam.cells \ μ.cells)

/-- The height `ht(B)` of a border strip (p. 345): its number of rows minus one (`0` for the
empty strip). -/
def cellsHeight (S : Finset (ℕ × ℕ)) : ℕ := (S.image Prod.fst).card - 1

end BorderStrips

/-! ### Plane partitions (Section 7.20) -/

/-- A plane partition (p. 365): an array `(π_{ij})_{i,j ≥ 1}` of nonnegative integers of finite
support, weakly decreasing along rows and down columns; `toFinsupp (i, j)` is the book's
`π_{i+1, j+1}`. -/
structure PlanePartition where
  /-- The entries, `(i, j) ↦ π_{i+1, j+1}`. -/
  toFinsupp : ℕ × ℕ →₀ ℕ
  antitone' : Antitone toFinsupp

namespace PlanePartition

variable (π : PlanePartition)

/-- The size `|π| = ∑ π_{ij}` (p. 365). -/
def size : ℕ := π.toFinsupp.sum fun _ v => v

/-- The trace `tr(π) = ∑ π_{ii}` (p. 365). -/
def trace : ℕ := π.toFinsupp.sum fun p v => if p.1 = p.2 then v else 0

/-- The shape of `π` (p. 365): the Young diagram of its parts (nonzero entries). -/
def shape : YoungDiagram where
  cells := π.toFinsupp.support
  isLowerSet := fun _ _ hba ha =>
    Finsupp.mem_support_iff.2 fun hb =>
      Finsupp.mem_support_iff.1 ha (Nat.le_zero.1 ((π.antitone' hba).trans_eq hb))

end PlanePartition

end

section RSK

/-- RSK's comparison (p. 316): `k` bumps an entry `a` with `k < a`. -/
def rskLt : ℕ → ℕ → Bool := fun k a => decide (k < a)

/-- RSK*'s comparison (p. 331): `k` bumps an entry `a` with `k ≤ a`. -/
def rskStarLt : ℕ → ℕ → Bool := fun k a => decide (k ≤ a)

/-- Bump `k` into one row: `k` replaces the leftmost entry `a` with `lt k a` (returned), or is
appended at the end (nothing returned). -/
def rowBumpBy (lt : ℕ → ℕ → Bool) : List ℕ → ℕ → List ℕ × Option ℕ
  | [], k => ([k], none)
  | a :: r, k =>
    if lt k a then (k :: r, Option.some a) else
      let p := rowBumpBy lt r k
      (a :: p.1, p.2)

/-- Row insertion of `k` into a tableau given by its rows, bumping by `lt`. -/
def rowInsertBy (lt : ℕ → ℕ → Bool) : List (List ℕ) → ℕ → List (List ℕ)
  | [], k => [[k]]
  | r :: rs, k =>
    match rowBumpBy lt r k with
    | (r', none) => r' :: rs
    | (r', Option.some b) => r' :: rowInsertBy lt rs b

/-- The insertion path with rows numbered from `i`: the (row, column) of the element placed in
each row. -/
def insertionPathFromBy (lt : ℕ → ℕ → Bool) : ℕ → List (List ℕ) → ℕ → List (ℕ × ℕ)
  | i, [], _ => [(i, 0)]
  | i, r :: rs, k =>
    match rowBumpBy lt r k with
    | (_, none) => [(i, (r.takeWhile fun a => !lt k a).length)]
    | (_, Option.some b) =>
      (i, (r.takeWhile fun a => !lt k a).length) :: insertionPathFromBy lt (i + 1) rs b

/-- The insertion path of `P ← k` (`0`-based positions), bumping by `lt`. -/
def insertionPathBy (lt : ℕ → ℕ → Bool) (P : List (List ℕ)) (k : ℕ) : List (ℕ × ℕ) :=
  insertionPathFromBy lt 0 P k

/-- The cell added by `P ← k`: the last position of the insertion path. -/
def newCellBy (lt : ℕ → ℕ → Bool) (P : List (List ℕ)) (k : ℕ) : ℕ × ℕ :=
  (insertionPathBy lt P k).getLast?.getD (0, 0)

/-- Append `i` at the end of row `r` (a new row if `r` is the number of rows). -/
def appendAtRow : List (List ℕ) → ℕ → ℕ → List (List ℕ)
  | [], _, i => [[i]]
  | r :: rs, 0, i => (r ++ [i]) :: rs
  | r :: rs, n + 1, i => r :: appendAtRow rs n i

/-- One step of RSK: `P(t+1) = P(t) ← j`, and `Q(t+1)` is `Q(t)` with `i` in the new cell. -/
def rskStepBy (lt : ℕ → ℕ → Bool) (PQ : List (List ℕ) × List (List ℕ)) (ij : ℕ × ℕ) :
    List (List ℕ) × List (List ℕ) :=
  (rowInsertBy lt PQ.1 ij.2, appendAtRow PQ.2 (newCellBy lt PQ.1 ij.2).1 ij.1)

/-- RSK applied to a two-line array, given as the list of its columns `(i_r, j_r)`. -/
def rskListBy (lt : ℕ → ℕ → Bool) (w : List (ℕ × ℕ)) : List (List ℕ) × List (List ℕ) :=
  w.foldl (rskStepBy lt) ([], [])

/-- Row insertion `P ← k` (p. 316). -/
def rowInsert : List (List ℕ) → ℕ → List (List ℕ) := rowInsertBy rskLt

/-- The insertion path `I(P ← k)` (p. 317), `0`-based positions. -/
def insertionPath : List (List ℕ) → ℕ → List (ℕ × ℕ) := insertionPathBy rskLt

/-- The cell added by `P ← k`. -/
def newCell : List (List ℕ) → ℕ → ℕ × ℕ := newCellBy rskLt

/-- RSK applied to a two-line array, given as the list of its columns. -/
def rskList : List (ℕ × ℕ) → List (List ℕ) × List (List ℕ) := rskListBy rskLt

/-- RSK* applied to a two-line array, given as the list of its columns. -/
def rskStarList : List (ℕ × ℕ) → List (List ℕ) × List (List ℕ) := rskListBy rskStarLt

/-- The two-line array `w_A` of an `ℕ`-matrix of finite support ((7.38), p. 318): its columns,
each `(i, j)` repeated `A (i, j)` times, in lexicographic order. -/
noncomputable def twoLineArray (A : ℕ × ℕ →₀ ℕ) : List (ℕ × ℕ) :=
  ((A.toMultiset.map toLex).sort (· ≤ ·)).map ofLex

/-- The RSK algorithm `A ↦ (P, Q)` (p. 318), as row lists. -/
noncomputable def rsk (A : ℕ × ℕ →₀ ℕ) : List (List ℕ) × List (List ℕ) :=
  rskList (twoLineArray A)

/-- The dual RSK algorithm `A ↦ (P, Q)` (RSK*, p. 331), as row lists. -/
noncomputable def rskStar (A : ℕ × ℕ →₀ ℕ) : List (List ℕ) × List (List ℕ) :=
  rskStarList (twoLineArray A)

/-- The row lists of a Mathlib semistandard tableau, rows top to bottom. -/
def ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) : List (List ℕ) :=
  μ.rowLens.mapIdx fun i l => (List.range l).map fun j => T i j

/-- The transpose `Aᵗ` of an `ℕ`-matrix (p. 324). -/
noncomputable def transposeMat (A : ℕ × ℕ →₀ ℕ) : ℕ × ℕ →₀ ℕ :=
  A.equivMapDomain (Equiv.prodComm ℕ ℕ)

/-- The permutation matrix of `w ∈ 𝔖_n` (p. 320), as an `ℕ`-matrix: a `1` in each position
`(i, w i)`. -/
noncomputable def permNatMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ × ℕ →₀ ℕ :=
  ∑ i : Fin n, single ((i : ℕ), (w i : ℕ)) 1

/-- The standardization of a word (p. 321): the `c₁` smallest letters become `0, …, c₁ - 1`
from left to right, and so on. -/
def stdWord (l : List ℕ) : List ℕ :=
  l.mapIdx fun p a => l.countP (· < a) + (l.take p).count a

/-- The standardization `w̃_A` of a two-line array (p. 321): top line `0, 1, …, n - 1`, bottom
line standardized. -/
def standardize (w : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range w.length).zip (stdWord (w.map Prod.snd))

end RSK

end SymmetricFunction

section PartitionRevLex

open Finset

/-- Reverse lexicographic order on `Par(n)` (p. 289): `μ ≤^R λ` iff `μ = λ`, or for some `i`,
`μ_1 = λ_1, …, μ_i = λ_i` and `μ_{i+1} < λ_{i+1}` (here `0`-indexed). -/
def RevLexLE {n : ℕ} (μ l : n.Partition) : Prop :=
  μ = l ∨ ∃ i : ℕ, (∀ j < i, partitionPart μ j = partitionPart l j) ∧
    partitionPart μ i < partitionPart l i

end PartitionRevLex

section SymmetricFunctionSpecialization

open MvPolynomial

noncomputable section

/-- A specialization of `Λ` (Definition 7.8.1): a unital ring homomorphism from `Λ = Λ_ℚ` to a
commutative `ℚ`-algebra `A` (a ring homomorphism between `ℚ`-algebras is `ℚ`-linear). -/
abbrev Specialization (A : Type*) [CommRing A] [Algebra ℚ A] :=
  symmetricFunctions ℚ →ₐ[ℚ] A

variable (R : Type*) [CommRing R]

/-- The involution `ω_n` of `Λ_n` (Proposition 7.8.2(b), p. 302): the algebra endomorphism of the
symmetric polynomials in `n` variables with `e_k ↦ h_k` for `1 ≤ k ≤ n`, through Mathlib's
fundamental theorem `MvPolynomial.esymmAlgEquiv` (`Λ_n = R[e_1, …, e_n]`). -/
def omegaFin (n : ℕ) : symmetricSubalgebra (Fin n) R →ₐ[R] symmetricSubalgebra (Fin n) R :=
  (aeval fun i : Fin n =>
      (⟨hsymm (Fin n) R (i + 1), (mem_symmetricSubalgebra _).2 (hsymm_isSymmetric _ _ _)⟩ :
        symmetricSubalgebra (Fin n) R)).comp
    (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm.toAlgHom

end

end SymmetricFunctionSpecialization

section SymmetricFunctionSchur

open MvPowerSeries

noncomputable section

/-- The exponent vector `λ + δ = (λ_1 + n - 1, λ_2 + n - 2, …, λ_n + 0)` of Section 7.15
(p. 334): the `i`-th entry (`0`-indexed) is `λ_{i+1} + n - 1 - i`. -/
def shiftedRows (n : ℕ) (lam : YoungDiagram) : Fin n → ℕ :=
  fun i => lam.rowLen i + staircase n i

/-- `B` is a scalar product `⟨ , ⟩_n` of Section 7.15 (p. 336): the Schur polynomials
`s_λ(x_1, …, x_n)` with `ℓ(λ) ≤ n` are orthonormal for `B`. Since these form a basis of `Λ_n`,
such a `B` is unique on `Λ_n × Λ_n`; its values off `Λ_n` play no role. -/
def IsSchurScalarProduct (n : ℕ) (B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ)) : Prop :=
  ∀ lam mu : YoungDiagram, lam.colLen 0 ≤ n → mu.colLen 0 ≤ n →
    B (schurPoly ℚ n lam) (schurPoly ℚ n mu) = by classical exact if lam = mu then 1 else 0

/-- `λ/ν` is a horizontal strip (p. 339): `ν ⊆ λ` and no two cells of `λ/ν` lie in the same
column. Its size is the number of cells of `λ/ν`. -/
def IsHorizontalStrip (nu lam : YoungDiagram) : Prop :=
  nu ≤ lam ∧ ∀ c ∈ lam.cells \ nu.cells, ∀ d ∈ lam.cells \ nu.cells, c.2 = d.2 → c = d

variable (R : Type*) [CommRing R]

/-- `1/k!` for an integer `k`, with `1/k! = 0` for `k < 0`, as in (7.71) (p. 344). -/
def invFactInt (k : ℤ) : ℚ :=
  if k < 0 then 0 else ((k.toNat).factorial : ℚ)⁻¹

end

end SymmetricFunctionSchur

section SymmetricGroupCharacter

open MvPowerSeries Finset

noncomputable section

/-! ### Border-strip tableaux and `χ^{λ/μ}(α)` (pp. 346-347) -/

section BorderStripTableaux

/-- The cells of a labelling `T` of the cells of `λ/μ` that carry the label `i`. -/
def labelCells {lam μ : YoungDiagram} {k : ℕ} (T : ↥(lam.cells \ μ.cells) → Fin k) (i : Fin k) :
    Finset (ℕ × ℕ) := by
  classical exact (univ.filter fun c => T c = i).map (Function.Embedding.subtype _)

/-- A border-strip tableau of shape `λ/μ` and type `α` (p. 346): a labelling `T` of the cells of
`λ/μ` by `0, …, ℓ(α) - 1` (the book's `1, …, ℓ(α)`) that weakly increases along rows and down
columns, uses the label `i` exactly `α_i` times, and whose label classes are border strips. -/
structure IsBorderStripTableau (lam μ : YoungDiagram) (α : List ℕ)
    (T : ↥(lam.cells \ μ.cells) → Fin α.length) : Prop where
  /-- `λ/μ` is a skew shape. -/
  le : μ ≤ lam
  /-- The labels weakly increase along each row. -/
  row_mono : ∀ c d : ↥(lam.cells \ μ.cells), c.1.1 = d.1.1 → c.1.2 ≤ d.1.2 → T c ≤ T d
  /-- The labels weakly increase down each column. -/
  col_mono : ∀ c d : ↥(lam.cells \ μ.cells), c.1.2 = d.1.2 → c.1.1 ≤ d.1.1 → T c ≤ T d
  /-- The label `i` is used `α_i` times. -/
  count : ∀ i : Fin α.length, (labelCells T i).card = α.get i
  /-- The cells labelled `i` form a (possibly empty) border strip. -/
  strip : ∀ i : Fin α.length, IsBorderStripCells (labelCells T i)

/-- The height `ht(T) = ht(B_1) + ⋯ + ht(B_k)` of a border-strip tableau (p. 347): the sum of the
heights of its label classes (an empty class contributes `0`). -/
def bstHeight {lam μ : YoungDiagram} {k : ℕ} (T : ↥(lam.cells \ μ.cells) → Fin k) : ℕ :=
  ∑ i : Fin k, cellsHeight (labelCells T i)

/-- `χ^{λ/μ}(α) = ∑_T (-1)^{ht(T)}` ((7.75), p. 347), over the border-strip tableaux `T` of shape
`λ/μ` and type `α`; it is `0` unless `μ ⊆ λ`. -/
def borderStripChar (lam μ : YoungDiagram) (α : List ℕ) : ℤ := by
  classical
  exact ∑ T : ↥(lam.cells \ μ.cells) → Fin α.length with IsBorderStripTableau lam μ α T,
    (-1 : ℤ) ^ bstHeight T

/-- `χ^λ(ν)` for partitions `λ` and `ν` ((7.75) with `μ = ∅`), the parts of `ν` read in
decreasing order. -/
def charValue {n m : ℕ} (lam : n.Partition) (ν : m.Partition) : ℤ :=
  borderStripChar (youngDiagramOf lam) ⊥ (ν.parts.sort (· ≥ ·))

/-- The staircase shape `δ = (m - 1, m - 2, …, 1)` of Proposition 7.17.7 (p. 348): the cells
`(i, j)` with `i + j + 2 ≤ m`. (Not the exponent vector `staircase n` of Section 7.15.) -/
def staircaseShape (m : ℕ) : YoungDiagram where
  cells := (range m ×ˢ range m).filter fun c => c.1 + c.2 + 2 ≤ m
  isLowerSet := fun _ _ hab hb => by
    rw [mem_coe, mem_filter, mem_product, mem_range, mem_range] at hb ⊢
    exact ⟨⟨lt_of_le_of_lt hab.1 hb.1.1, lt_of_le_of_lt hab.2 hb.1.2⟩,
      le_trans (Nat.add_le_add_right (Nat.add_le_add hab.1 hab.2) 2) hb.2⟩

end BorderStripTableaux

/-! ### Class functions, induction and the characteristic map (pp. 349-354) -/

section ClassFunctions

/-- The class functions on a group `G` (p. 349): the functions `G → ℚ` constant on conjugacy
classes; `CFⁿ = classFunctions (Equiv.Perm (Fin n))`. -/
def classFunctions (G : Type*) [Group G] : Submodule ℚ (G → ℚ) where
  carrier := {f | ∀ g h : G, f (h * g * h⁻¹) = f g}
  add_mem' := by
    intro f g hf hg x y
    simp only [Pi.add_apply, hf x y, hg x y]
  zero_mem' := by
    intro x y
    rfl
  smul_mem' := by
    intro c f hf x y
    simp only [Pi.smul_apply, hf x y]

/-- The scalar product `⟨f, g⟩ = (1/#G) ∑_{w ∈ G} f(w) g(w)` of functions on a finite group
(p. 349, with `G = 𝔖ₙ`, `#G = n!`). -/
def cfInner {G : Type*} [Fintype G] (f g : G → ℚ) : ℚ :=
  (Fintype.card G : ℚ)⁻¹ * ∑ w, f w * g w

/-- Induction of a function along a homomorphism `φ : H →* G` (p. 350):
`(ind f)(g) = (1/#H) ∑_{x ∈ G} ∑_{h ∈ H, φ h = x⁻¹ g x} f(h)`; for `φ` the inclusion of a subgroup
`H ≤ G` and `f` a class function this is the induced class function `ind_H^G f`. -/
def indClassFun {H G : Type*} [Group H] [Group G] [Fintype H] [Fintype G] [DecidableEq G]
    (φ : H →* G) (f : H → ℚ) : G → ℚ :=
  fun g => (Fintype.card H : ℚ)⁻¹ * ∑ x : G, ∑ h : H, if φ h = x⁻¹ * g * x then f h else 0

/-- The Young subgroup `𝔖_α = 𝔖_{α_1} × ⋯ × 𝔖_{α_ℓ}` of `𝔖ₙ` (p. 350), `α` a composition of
`n`: the permutations that map each block of consecutive integers of `α` to itself. -/
def youngSubgroup {n : ℕ} (α : Composition n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {w | ∀ j, α.index (w j) = α.index j}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro v w hv hw j
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hv (w j), hw j]
  inv_mem' := by
    intro w hw j
    have h := hw (w⁻¹ j)
    rw [show w (w⁻¹ j) = j by simp] at h
    exact h.symm

/-- The characteristic map `ch : CFⁿ → Λⁿ` (pp. 351-352):
`ch f = (1/n!) ∑_{w ∈ 𝔖ₙ} f(w) p_{ρ(w)}`, `ρ(w)` the cycle type of `w`. -/
def charMap (n : ℕ) (f : Equiv.Perm (Fin n) → ℚ) : MvPowerSeries ℕ ℚ :=
  (n.factorial : ℚ)⁻¹ • ∑ w : Equiv.Perm (Fin n), f w • psumPartFun ℚ w.partition

/-- The embedding `𝔖_m × 𝔖_n → 𝔖_{m+n}`, `𝔖_m` permuting `1, …, m` and `𝔖_n` permuting
`m + 1, …, m + n` (p. 352). -/
def youngEmbed (m n : ℕ) :
    Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m + n)) :=
  (finSumFinEquiv.permCongrHom.toMonoidHom).comp (Equiv.Perm.sumCongrHom (Fin m) (Fin n))

/-- The induction product `f ∘ g = ind_{𝔖_m × 𝔖_n}^{𝔖_{m+n}} (f × g)` of `f ∈ CF^m` and
`g ∈ CFⁿ` (p. 352), `(f × g)(u, v) = f(u) g(v)`. -/
def inductionProduct {m n : ℕ} (f : Equiv.Perm (Fin m) → ℚ) (g : Equiv.Perm (Fin n) → ℚ) :
    Equiv.Perm (Fin (m + n)) → ℚ :=
  indClassFun (youngEmbed m n) fun p => f p.1 * g p.2

/-- `η^α`, the character of the induced representation `1_{𝔖_α}^{𝔖ₙ}` (p. 353): the trivial
character of the Young subgroup `𝔖_α` induced to `𝔖ₙ`. -/
def eta {n : ℕ} (α : Composition n) : Equiv.Perm (Fin n) → ℚ := by
  classical exact indClassFun (youngSubgroup α).subtype fun _ => 1

/-- The virtual characters `Rⁿ` of `𝔖ₙ` (pp. 353-354): the functions `𝔖ₙ → ℚ` that are a
difference `χ_V - χ_W` of the characters of two finite-dimensional complex representations. -/
def virtualCharacters (n : ℕ) : Set (Equiv.Perm (Fin n) → ℚ) :=
  {f | ∃ V W : FDRep ℂ (Equiv.Perm (Fin n)), ∀ w, (f w : ℂ) = V.character w - W.character w}

/-- `χ^λ` as a function on `𝔖ₙ` (p. 354): `χ^λ(w) = χ^λ(ρ(w))`, `ρ(w)` the cycle type of `w`. -/
def chi {n : ℕ} (lam : n.Partition) (w : Equiv.Perm (Fin n)) : ℤ :=
  borderStripChar (youngDiagramOf lam) ⊥ (w.partition.parts.sort (· ≥ ·))

end ClassFunctions

end

end SymmetricGroupCharacter

section SymmetricFunctionQuasiSymmetric

open MvPowerSeries Finsupp Finset

noncomputable section

/-! ### Quasisymmetric functions (pp. 356-357) -/

section QSym

variable (R : Type*) [CommRing R]

/-- `𝒬ⁿ`, the quasisymmetric functions homogeneous of degree `n` (p. 356). -/
def qsymDeg (n : ℕ) : Submodule R (MvPowerSeries ℕ R) where
  carrier := {f | IsQuasisymmetric R f ∧ f ∈ homogeneousSeries R n}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨fun d e h => by simp only [map_add, hf d e h, hg d e h], add_mem hf' hg'⟩
  zero_mem' := ⟨fun d e _ => by simp, zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨fun d e h => by simp only [map_smul, hf d e h], Submodule.smul_mem _ c hf'⟩

/-- `∑_{f ∈ A} x^f` (p. 358), coefficientwise: the coefficient of `x^d` is the number of
`f ∈ A` with `x^f = x^d`. -/
def funSetGF {X : Type*} [Fintype X] (A : Set (X → ℕ)) : MvPowerSeries ℕ R :=
  fun d => (Nat.card {f : X → ℕ // f ∈ A ∧ funContent f = d} : R)

end QSym

/-! ### Reverse compatible functions and reverse `(P, ω)`-partitions (pp. 358-360) -/

section ReversePartitions

/-- `f : [n] → β` is reverse `π`-compatible (p. 358): `f(π_1) ≤ ⋯ ≤ f(π_n)`, and
`f(π_i) < f(π_{i+1})` whenever `π_i > π_{i+1}`. -/
def IsReverseCompatible {n : ℕ} {β : Type*} [LinearOrder β] (π : Equiv.Perm (Fin n))
    (f : Fin n → β) : Prop :=
  (∀ a b : Fin n, b.val = a.val + 1 → f (π a) ≤ f (π b)) ∧
    ∀ a b : Fin n, b.val = a.val + 1 → π b < π a → f (π a) < f (π b)

/-- `S^r_π`, the reverse `π`-compatible functions `[n] → ℕ` (p. 358; the book's `ℙ`, shifted). -/
def reverseCompatSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Set (Fin n → ℕ) :=
  {f | IsReverseCompatible π f}

variable {α : Type*} [PartialOrder α] {p : ℕ}

/-- A reverse `(P, ω)`-partition (p. 359), `ω` a labeling of `P`: `σ : P → ℕ` (the book's `ℙ`,
shifted) with (R1) `s ≤ t ⇒ σ(s) ≤ σ(t)` and (R2) `s < t`, `ω(s) > ω(t) ⇒ σ(s) < σ(t)`. -/
def IsReversePOmegaPartition (ω : α ≃ Fin p) (σ : α → ℕ) : Prop :=
  Monotone σ ∧ ∀ s t, s < t → ω t < ω s → σ s < σ t

variable (R : Type*) [CommRing R]

/-- `K_{P,ω}(x) = ∑_σ x^σ`, the sum over the reverse `(P, ω)`-partitions (p. 360). -/
def reversePOmegaGF [Fintype α] (ω : α ≃ Fin p) : MvPowerSeries ℕ R :=
  funSetGF R {σ | IsReversePOmegaPartition ω σ}

end ReversePartitions

/-! ### The poset `P_{λ/μ}` and the Schur labeling (p. 360) -/

section SkewPoset

/-- `P_{λ/μ}` (p. 360): the cells of `λ/μ` (`0`-indexed `(row, column)`), ordered
componentwise. -/
abbrev SkewCells (lam mu : YoungDiagram) : Type :=
  {c : ℕ × ℕ // c ∈ lam.cells \ mu.cells}

/-- The cells of `λ/μ` keyed by `(column, row reversed)`, ordered lexicographically: the order in
which the Schur labeling numbers them. -/
abbrev SchurKeyCells (lam mu : YoungDiagram) : Type :=
  {x : Lex (ℕ × ℕᵒᵈ) // (OrderDual.ofDual (ofLex x).2, (ofLex x).1) ∈ lam.cells \ mu.cells}

/-- The cells of `λ/μ` as `SchurKeyCells`. -/
def schurCellEquiv (lam mu : YoungDiagram) : SkewCells lam mu ≃ SchurKeyCells lam mu where
  toFun c := ⟨toLex (c.1.2, OrderDual.toDual c.1.1), c.2⟩
  invFun x := ⟨(OrderDual.ofDual (ofLex x.1).2, (ofLex x.1).1), x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (lam mu : YoungDiagram) : Fintype (SchurKeyCells lam mu) :=
  Fintype.ofEquiv _ (schurCellEquiv lam mu)

/-- The Schur labeling `ω_{λ/μ}` (p. 360): the cells of the first column are labeled from the
bottom up, then those of the second column, and so on (labels `0, 1, …`, the book's `1, 2, …`). -/
def schurLabeling (lam mu : YoungDiagram) :
    SkewCells lam mu ≃ Fin (Fintype.card (SkewCells lam mu)) :=
  (schurCellEquiv lam mu).trans
    (Fintype.orderIsoFinOfCardEq (SchurKeyCells lam mu)
      (Fintype.card_congr (schurCellEquiv lam mu)).symm).symm.toEquiv

end SkewPoset

/-! ### Standard Young tableaux of skew shape and their descents (pp. 361-364) -/

section SkewSYT

variable {lam mu : YoungDiagram}

/-- A semistandard tableau of shape `λ/μ` is standard (p. 361) if its type is `1^N`,
`N = |λ/μ|`: its entries are `0, …, N - 1` (the book's `1, …, N`), each once. -/
def IsSkewStandardTableau (T : SkewSemistandardYoungTableau lam mu) : Prop :=
  ∀ k, T.content k = onesExp (lam.cells \ mu.cells).card k

/-- The standard Young tableaux of shape `λ/μ` (p. 361): the SSYT of shape `λ/μ` and type `1^N`
(empty unless `μ ⊆ λ`). -/
abbrev SkewStandardYoungTableau (lam mu : YoungDiagram) : Type :=
  {T : SkewSemistandardYoungTableau lam mu // IsSkewStandardTableau T}

/-- There are finitely many standard Young tableaux of shape `λ/μ`. -/
theorem finite_skewStandardYoungTableau (lam mu : YoungDiagram) :
    Finite (SkewStandardYoungTableau lam mu) :=
  sorry

instance (lam mu : YoungDiagram) : Finite (SkewStandardYoungTableau lam mu) :=
  finite_skewStandardYoungTableau lam mu

instance (lam mu : YoungDiagram) : Fintype (SkewStandardYoungTableau lam mu) :=
  Fintype.ofFinite _

/-- The descent set `D(T)` of a standard tableau of shape `λ/μ` (p. 361), `1`-based: the `i`
such that `i + 1` lies in a lower row than `i` (in our entries: `i` lower than `i - 1`). -/
def skewSytDescentSet (T : SkewStandardYoungTableau lam mu) : Finset ℕ :=
  (range (lam.cells \ mu.cells).card).filter fun i => 1 ≤ i ∧
    ∃ c ∈ lam.cells \ mu.cells, ∃ d ∈ lam.cells \ mu.cells,
      T.1 c.1 c.2 + 1 = i ∧ T.1 d.1 d.2 = i ∧ c.1 < d.1

/-- `maj(T) = ∑_{i ∈ D(T)} i` (p. 363). -/
def sytMaj (T : SkewStandardYoungTableau lam mu) : ℕ :=
  ∑ i ∈ skewSytDescentSet T, i

/-- `d(T) = #D(T)`, the number of descents (p. 364). -/
def sytDes (T : SkewStandardYoungTableau lam mu) : ℕ :=
  (skewSytDescentSet T).card

end SkewSYT

end

end SymmetricFunctionQuasiSymmetric

section PlanePartitionBasic

open Finset

namespace PlanePartition

variable (π : PlanePartition)

/-- The number of rows `ℓ₁(π)` of a plane partition (p. 365): the number of nonzero rows, the
length `ℓ(λ)` of its shape `λ`. -/
def numRows : ℕ := π.shape.colLen 0

/-- The number of columns `ℓ₂(π)` of a plane partition (p. 365): the number of nonzero columns,
the largest part `λ₁` of its shape `λ`. -/
def numCols : ℕ := π.shape.rowLen 0

/-- A plane partition `σ` is symmetric (p. 369) if `σ_{ij} = σ_{ji}` for all `i, j`. -/
def IsSymmetric : Prop := ∀ i j : ℕ, π.toFinsupp (i, j) = π.toFinsupp (j, i)

/-- The diagram `D(π) = {(i, j, k) ∈ ℙ³ : 1 ≤ k ≤ π_{ij}}` of a plane partition (p. 371), in
`0`-based coordinates: `(i, j, k)` with `k < π_{i+1, j+1}`. -/
def diagram : Set (ℕ × ℕ × ℕ) := {p | p.2.2 < π.toFinsupp (p.1, p.2.1)}

end PlanePartition

/-- `𝒫(r, c)` (p. 365): the plane partitions with at most `r` rows and at most `c` columns. -/
def planePartitionsRC (r c : ℕ) : Set PlanePartition :=
  {π | π.numRows ≤ r ∧ π.numCols ≤ c}

/-- `𝒫(r)` (p. 369): the plane partitions with at most `r` rows. -/
def planePartitionsR (r : ℕ) : Set PlanePartition := {π | π.numRows ≤ r}

/-- `𝒮(r)` (p. 369): the symmetric plane partitions with at most `r` rows. -/
def symmPlanePartitionsR (r : ℕ) : Set PlanePartition := {π | π.IsSymmetric ∧ π.numRows ≤ r}

/-- The box `B(r, c, t) = [r] × [c] × [t] ⊆ ℙ³` (p. 372), in `0`-based coordinates. A plane
partition `π` is contained in it, `π ⊆ B(r, c, t)`, when `π.diagram ⊆ box r c t`. -/
def box (r c t : ℕ) : Set (ℕ × ℕ × ℕ) := {p | p.1 < r ∧ p.2.1 < c ∧ p.2.2 < t}

end PlanePartitionBasic

section YoungTableauBorderStrip

open Finset

/-- The Young diagram whose row lengths are the entries of `l`, sorted into decreasing order
(the shape of a row list whose rows already decrease in length). -/
def diagramOfRowLens (l : List ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens ((l : Multiset ℕ).sort (· ≥ ·))
    (List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _))

/-! ### Border strips of compositions (p. 383) -/

/-- The border strip `B_α` of a composition `α = (α_1, …, α_ℓ)` of `n` (p. 383), as a skew shape
`λ/μ` given by the pair `(λ, μ)`: `α_i` squares in row `ℓ - i + 1`, consecutive rows sharing
one column. Counting rows from the bottom by `k = 0, …, ℓ - 1`, row `k` occupies the columns
`α_1 + ⋯ + α_k - k, …, α_1 + ⋯ + α_{k+1} - k - 1`. -/
def borderStrip {n : ℕ} (α : Composition n) : YoungDiagram × YoungDiagram :=
  (diagramOfRowLens ((List.range α.length).map fun k => (α.blocks.take (k + 1)).sum - k),
    diagramOfRowLens ((List.range α.length).map fun k => (α.blocks.take k).sum - k))

/-! ### Increasing and decreasing subsequences (pp. 386, 389) -/

section Subsequences

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A word `w` has an increasing subsequence of length `k` (p. 386): positions
`i₁ < ⋯ < i_k` with `w i₁ < ⋯ < w i_k`. -/
def HasIncreasingSubseq (w : Fin n → α) (k : ℕ) : Prop :=
  ∃ f : Fin k → Fin n, (∀ a b, a < b → f a < f b) ∧ ∀ a b, a < b → w (f a) < w (f b)

/-- Having an increasing subsequence of length `k` is decidable. -/
instance (w : Fin n → α) (k : ℕ) : Decidable (HasIncreasingSubseq w k) := by
  unfold HasIncreasingSubseq; infer_instance

/-- `is(w)`, the length of the longest increasing subsequence of `w` (p. 386). -/
def lisLength (w : Fin n → α) : ℕ := Nat.findGreatest (HasIncreasingSubseq w) n

/-- `ds(w)`, the length of the longest decreasing subsequence of `w` (p. 389), through
Chapter 1's `HasDecreasingSubseq`. -/
def ldsLength (w : Fin n → α) : ℕ := Nat.findGreatest (HasDecreasingSubseq w) n

/-- The length of the longest increasing subsequence of `w` whose last term is at position `k`
(p. 386). -/
def lisEndingAt (w : Fin n → α) (k : Fin n) : ℕ := by
  classical exact Nat.findGreatest (fun l => ∃ f : Fin (l + 1) → Fin n,
    StrictMono f ∧ StrictMono (w ∘ f) ∧ f (Fin.last l) = k) n + 1

/-- The length of the longest subsequence of `w` that is a union of `i` increasing subsequences
(p. 387): the largest `#s` over the sets `s` of positions that are a union of `i` sets, on each
of which `w` is strictly increasing (some of them may be empty). -/
def maxIncUnionLength (w : Fin n → α) (i : ℕ) : ℕ := by
  classical exact ((univ : Finset (Finset (Fin n))).filter fun s =>
    ∃ f : Fin i → Finset (Fin n), (∀ j, StrictMonoOn w (f j : Set (Fin n))) ∧
      s = univ.biUnion f).sup card

/-- The length of the longest subsequence of `w` that is a union of `i` decreasing subsequences
(p. 389). -/
def maxDecUnionLength (w : Fin n → α) (i : ℕ) : ℕ := by
  classical exact ((univ : Finset (Finset (Fin n))).filter fun s =>
    ∃ f : Fin i → Finset (Fin n), (∀ j, StrictAntiOn w (f j : Set (Fin n))) ∧
      s = univ.biUnion f).sup card

end Subsequences

/-- `r_i(w)` (p. 386): the rightmost value `j` of `w` (in our values, `0, …, n - 1`) such that
the longest increasing subsequence of `w` ending at `j` has length `i`; `⊥` ("undefined") when
there is none, i.e. for `i = 0` or `i > is(w)`. -/
def rTerm {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ) : WithBot ℕ :=
  ((univ.filter fun k => lisEndingAt (⇑w) k = i).max).map fun k => ((w k : Fin n) : ℕ)

/-! ### The shape of a permutation (p. 387) -/

/-- `sh(w)` (p. 387): the shape of the insertion tableau `P` (equivalently of `Q`) of
`w →RSK (P, Q)`. -/
noncomputable def rskShape {n : ℕ} (w : Equiv.Perm (Fin n)) : YoungDiagram :=
  diagramOfRowLens ((rsk (permNatMatrix w)).1.map List.length)

/-! ### Column insertion (p. 388) -/

/-- A tableau given by its rows (top row first) with distinct entries (p. 388): every row is
nonempty and strictly increasing, the rows weakly decrease in length, the columns strictly
increase downward, and no entry occurs twice. -/
def IsDistinctTableau (T : List (List ℕ)) : Prop :=
  T.flatten.Nodup ∧ (∀ r ∈ T, r ≠ [] ∧ r.Pairwise (· < ·)) ∧
    (T.map List.length).Pairwise (· ≥ ·) ∧
    ∀ i j, j < (T.getD (i + 1) []).length →
      (T.getD i []).getD j 0 < (T.getD (i + 1) []).getD j 0

/-- Column insertion `k → T` (p. 388): row insertion with the roles of rows and columns
interchanged, `(k → T) = (Tᵗ ← k)ᵗ` (the transpose of a row list is `List.transpose`). -/
def colInsert (k : ℕ) (T : List (List ℕ)) : List (List ℕ) :=
  (rowInsert T.transpose k).transpose

end YoungTableauBorderStrip

section SymmetricFunctionPowerSums

open MvPowerSeries Finset

/-- `R_{λμ}` ((7.14)-(7.15), p. 297): the number of ordered partitions `(B_1, …, B_k)` of
`[ℓ(λ)]`, `k = ℓ(μ)`, with `μ_j = ∑_{i ∈ B_j} λ_i` for every `j`. An ordered partition is
encoded by the map sending `i` to the index of its block; the blocks are nonempty because every
part `μ_j` is positive. -/
noncomputable def orderedPartitionCount {n : ℕ} (lam μ : n.Partition) : ℕ :=
  Nat.card {f : Fin lam.parts.card → Fin μ.parts.card //
    ∀ j, ∑ i with f i = j, partitionPart lam i = partitionPart μ j}

variable (R : Type*) [CommRing R]

end SymmetricFunctionPowerSums

section YoungTableauStandard

open Finset

/-- The lattice permutations (Yamanouchi words, ballot sequences) of type `λ ⊢ n` (p. 313):
the words `a₁ a₂ ⋯ aₙ`, here `a : Fin n → ℕ` with letters `0, 1, …` (the book's `1, 2, …`),
in which the letter `i` occurs `λ_{i+1}` times, and such that in every left factor
`a₁ ⋯ a_j` the number of `i`'s is at least the number of `(i + 1)`'s, for all `i`. -/
def latticeWords {n : ℕ} (lam : n.Partition) : Set (Fin n → ℕ) :=
  {a | (∀ i : ℕ, #{k | a k = i} = partitionPart lam i) ∧
    ∀ j ≤ n, ∀ i : ℕ,
      #{k : Fin n | (k : ℕ) < j ∧ a k = i + 1} ≤ #{k : Fin n | (k : ℕ) < j ∧ a k = i}}

/-- The lattice paths of Proposition 7.10.3(e) (p. 313): sequences `0 = v₀, v₁, …, vₙ` of
lattice points, `vₙ = (λ₁, λ₂, …)` (coordinate `i` of `vₙ` is `partitionPart λ i`), each step a
unit coordinate vector, every `v_k` in the cone `x₁ ≥ x₂ ≥ ⋯ ≥ 0`. Coordinates are `0`-indexed,
points are finitely supported vectors `ℕ →₀ ℕ`; coordinates beyond `ℓ(λ)` stay `0`. -/
def conePaths {n : ℕ} (lam : n.Partition) : Set (Fin (n + 1) → ℕ →₀ ℕ) :=
  {v | v 0 = 0 ∧ (∀ i, v (Fin.last n) i = partitionPart lam i) ∧
    (∀ k : Fin n, ∃ i, v k.succ = v k.castSucc + Finsupp.single i 1) ∧
    ∀ k, Antitone ⇑(v k)}

end YoungTableauStandard

section YoungTableauDualRSK

open MvPowerSeries Finsupp

open scoped MvPowerSeries.WithPiTopology

noncomputable section

/-! ### The transpose of a tableau (p. 332) -/

/-- The columns of a tableau `T`, each read top to bottom, as row lists: the `j`-th list is
column `j` of `T`. For an SSYT `T` of shape `μᵗ`, `ssytCols T` is the tableau `P` of shape `μ`
with `Pᵗ = T` (p. 332): "`Pᵗ` is an SSYT" is read as "`P = ssytCols T` for an SSYT `T`". -/
def ssytCols {ν : YoungDiagram} (T : SemistandardYoungTableau ν) : List (List ℕ) :=
  ν.transpose.rowLens.mapIdx fun j l => (List.range l).map fun i => T i j

/-! ### `ω_y` and Lemma 7.14.4 -/

section OmegaY

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^α` in a series `F` in the two alphabets `x, y`, a series in `y`
(written in the variables of `MvPowerSeries ℕ R`): its coefficient of `y^β` is that of
`x^α y^β` in `F`. -/
def coeffX (α : ℕ →₀ ℕ) (F : MvPowerSeries (ℕ ⊕ ℕ) R) : MvPowerSeries ℕ R :=
  fun β => coeff (Finsupp.sumElim α β) F

/-- `ω_y`, `ω` acting on the `y` variables only, the `x_i` regarded as constants (p. 332), read
coefficientwise in `x`: the coefficient of `x^α y^β` in `ω_y F` is the coefficient of `y^β` in
`ω` applied to the `x^α`-coefficient `coeffX α F` of `F`. -/
def omegaY (F : MvPowerSeries (ℕ ⊕ ℕ) R) : MvPowerSeries (ℕ ⊕ ℕ) R :=
  fun d => coeff (sumFinsuppEquivProdFinsupp d).2
    (omegaInvolution R (coeffX R (sumFinsuppEquivProdFinsupp d).1 F))

end OmegaY

end

end YoungTableauDualRSK

section YoungTableauGrowth

open Finsupp

noncomputable section

/-- The local rules (L1)-(L4) (p. 328): the label `ρ` of the upper right corner of a square whose
lower left, upper left and lower right corners are `λ`, `μ`, `ν` (row-length vectors, row `r` the
book's part `r + 1`), `x` saying whether it holds an `X`: (L4) `λ` plus `1` in its first part if
it does; else (L1), (L2) `μ` plus `μ - λ` shifted down one part if `μ = ν`, and (L3) the partwise
maximum `μ ∪ ν` if `μ ≠ ν`. Off the book's hypotheses ((L2) `|μ/λ| = 1`, (L4) `λ = μ = ν`) the
value is a harmless extension. -/
def localRule (lam mu nu : ℕ →₀ ℕ) (x : Bool) : ℕ →₀ ℕ :=
  if x then lam + single 0 1
  else if mu = nu then mu + (mu - lam).mapDomain Nat.succ
  else mu ⊔ nu

/-- Whether the square of the `n × n` array of `w ∈ 𝔖_n` with lower left corner `(i, j)` (row `i`
from the bottom, column `j` from the left, `0`-based) holds an `X` (p. 327): the `X` of column `j`
sits in the `w j`-th square from the bottom (`0`-based), the book's `X` in the `w_{j+1}`-th square
of column `j + 1`. -/
def hasX {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) : Bool :=
  if h : j < n then decide ((w ⟨j, h⟩ : ℕ) = i) else false

/-- The growth diagram `𝒢_w` of `w ∈ 𝔖_n` (pp. 327-328): `growthDiagram w i j` is the book's
`ν(i, j)`, the partition (as a row-length vector) labelling the corner in row `i` from the bottom
and column `j` from the left. The bottom row (`i = 0`) and left column (`j = 0`) are labelled `∅`,
and the upper right corner of the square with lower left corner `(i, j)` is labelled by the local
rules (L1)-(L4) from the labels `ν(i, j)`, `ν(i + 1, j)`, `ν(i, j + 1)` of its other corners. The
book uses the labels for `i, j ≤ n`; the recursion also runs beyond. -/
def growthDiagram {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ → ℕ → (ℕ →₀ ℕ)
  | 0, _ => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 =>
    localRule (growthDiagram w i j) (growthDiagram w (i + 1) j) (growthDiagram w i (j + 1))
      (hasX w i j)
termination_by i j => i + j

/-- The tableau of a chain `c 0 ⊆ c 1 ⊆ ⋯ ⊆ c m` of partitions (row-length vectors), each
adding one cell (Prop 7.10.3(a), used on p. 328): the entry `k < m` (the book's `k + 1`) is placed
in the cell `c (k + 1) / c k`; as a list of rows, row `r` lists the `k < m` with
`c (k + 1) r ≠ c k r` in increasing order, empty rows dropped. -/
def tabOfChain (c : ℕ → (ℕ →₀ ℕ)) (m : ℕ) : List (List ℕ) :=
  ((List.range m).map fun r => (List.range m).filter fun k => decide (c (k + 1) r ≠ c k r)).filter
    fun l => !l.isEmpty

/-- `P_w` (p. 328): the standard tableau of the chain `∅ = λ⁰ ⊂ λ¹ ⊂ ⋯ ⊂ λⁿ` of the labels
`λ^i = ν(i, n)` of the rightmost column of the growth diagram, as a list of rows. -/
def growthP {n : ℕ} (w : Equiv.Perm (Fin n)) : List (List ℕ) :=
  tabOfChain (fun i => growthDiagram w i n) n

/-- `Q_w` (p. 328): the standard tableau of the chain `∅ = μ⁰ ⊂ μ¹ ⊂ ⋯ ⊂ μⁿ` of the labels
`μ^j = ν(n, j)` of the top row of the growth diagram, as a list of rows. -/
def growthQ {n : ℕ} (w : Equiv.Perm (Fin n)) : List (List ℕ) :=
  tabOfChain (fun j => growthDiagram w n j) n

end

end YoungTableauGrowth

section YoungTableauInversionPoset

open Finset

/-! ### The inversion poset -/

/-- The two-line array `w_A = (u / v)` of `A` has distinct `u_i`'s and distinct `v_j`'s (p. 325).
Equivalently, `A` is a `(0,1)`-matrix with at most one `1` in each row and each column. -/
def HasDistinctTwoLineEntries (A : ℕ × ℕ →₀ ℕ) : Prop :=
  ((twoLineArray A).map Prod.fst).Nodup ∧ ((twoLineArray A).map Prod.snd).Nodup

/-- The strict order of the inversion poset (p. 325): `ab < cd` if `a < c` and `b < d`. -/
def InvLT (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∧ p.2 < q.2

instance InvLT.instDecidable (p q : ℕ × ℕ) : Decidable (InvLT p q) := by
  unfold InvLT; infer_instance

/-- The vertices of the inversion poset `I(A)` (p. 325): the columns `ab` of the two-line array
`w_A`, i.e. the positions `(a, b)` of the nonzero entries of `A`. The order is `InvLT`. -/
def InversionPoset (A : ℕ × ℕ →₀ ℕ) : Type := {p : ℕ × ℕ // p ∈ A.support}

/-- The partial order of the inversion poset `I(A)` (p. 325): `ab < cd` if and only if `a < c`
and `b < d`, and `ab ≤ cd` if `ab = cd` or `ab < cd`. -/
instance InversionPoset.instPartialOrder (A : ℕ × ℕ →₀ ℕ) : PartialOrder (InversionPoset A) where
  le p q := p = q ∨ InvLT p.1 q.1
  lt p q := InvLT p.1 q.1
  le_refl p := Or.inl rfl
  le_trans p q r := by
    rintro (rfl | hpq) (rfl | hqr)
    · exact Or.inl rfl
    · exact Or.inr hqr
    · exact Or.inr hpq
    · exact Or.inr ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩
  lt_iff_le_not_ge p q := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact lt_irrefl _ h.1
      · exact lt_asymm h.1 h'.1
    · rintro ⟨rfl | h, h'⟩
      · exact absurd (Or.inl rfl) h'
      · exact h
  le_antisymm p q := by
    rintro (rfl | hpq) (h | hqp)
    · rfl
    · rfl
    · exact h.symm
    · exact absurd hqp.1 (lt_asymm hpq.1)

/-! ### The antichains `I₁, I₂, …` -/

/-- The minimal elements of a finite set `T ⊆ ℕ × ℕ` for the order of the inversion poset. -/
def invMinimals (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter fun p => ∀ q ∈ T, ¬ InvLT q p

/-- `I - I₁ - ⋯ - Iᵢ` (p. 325), with `invRemaining S 0 = S`. -/
def invRemaining (S : Finset (ℕ × ℕ)) : ℕ → Finset (ℕ × ℕ)
  | 0 => S
  | i + 1 => invRemaining S i \ invMinimals (invRemaining S i)

/-- The antichain `I_{i+1}` of the inversion poset on `S` (p. 325): the set of minimal elements of
`I - I₁ - ⋯ - Iᵢ`. For `S = A.support` these are the antichains of `I(A)`. -/
def invLayer (S : Finset (ℕ × ℕ)) (i : ℕ) : Finset (ℕ × ℕ) := invMinimals (invRemaining S i)

/-- The number `d` of nonempty antichains `I₁, …, I_d` (p. 325). Every layer is empty from the
`(#S + 1)`-st on, and the nonempty ones are `I₁, …, I_d`. -/
def numInvLayers (S : Finset (ℕ × ℕ)) : ℕ :=
  ((Finset.range (S.card + 1)).filter fun i => (invLayer S i).Nonempty).card

/-- The labelling (7.48) of the antichain `I_{i+1}`: its elements `(u_{i1}, v_{i1}), …,
(u_{in_i}, v_{in_i})` listed in lexicographic order, which is the order of increasing `u`. -/
def invLayerList (S : Finset (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) :=
  (((invLayer S i).map toLex.toEmbedding).sort (· ≤ ·)).map ofLex

end YoungTableauInversionPoset

section PlanePartitionHillmanGrassl

open Finset

noncomputable section

/-! ### Weak reverse plane partitions (p. 379) -/

/-- A weak reverse plane partition of shape `μ` (p. 379): an array of natural numbers on the
cells of `μ`, weakly increasing along rows and down columns (`0` may be a part), and `0` off
the cells. The nonweak ones (reverse plane partitions proper) are those whose entries on the
cells are all positive. -/
@[ext]
structure WeakRPP (μ : YoungDiagram) where
  /-- The entries, `(i, j) ↦ π_{i+1, j+1}`. -/
  entry : ℕ → ℕ → ℕ
  /-- Rows weakly increase. -/
  row_weak : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ μ → entry i j₁ ≤ entry i j₂
  /-- Columns weakly increase. -/
  col_weak : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ μ → entry i₁ j ≤ entry i₂ j
  /-- The entries off the cells of `μ` are `0`. -/
  zeros : ∀ {i j : ℕ}, (i, j) ∉ μ → entry i j = 0

namespace WeakRPP

variable {μ : YoungDiagram}

/-- The size `|π|` of a weak reverse plane partition (p. 379): the sum of its entries. -/
def size (π : WeakRPP μ) : ℕ := ∑ c ∈ μ.cells, π.entry c.1 c.2

end WeakRPP

/-- The generating function `∑_π q^{|π|}` of the weak reverse plane partitions of shape `μ`
(the left side of (7.112), p. 379): the coefficient of `q^k` is the number of `π` with
`|π| = k`, a finite number since every entry of such a `π` is at most `k`. -/
def weakRPPGenFun (R : Type*) [CommRing R] (μ : YoungDiagram) : PowerSeries R :=
  PowerSeries.mk fun k => (Nat.card {π : WeakRPP μ // π.size = k} : R)

/-- The generating function `∑_π q^{|π|}` of the (nonweak) reverse plane partitions of shape `μ`
(p. 380): the weak ones whose entries on the cells of `μ` are all positive. -/
def rppGenFun (R : Type*) [CommRing R] (μ : YoungDiagram) : PowerSeries R :=
  PowerSeries.mk fun k =>
    (Nat.card {π : WeakRPP μ // (∀ c ∈ μ.cells, 0 < π.entry c.1 c.2) ∧ π.size = k} : R)

end

end PlanePartitionHillmanGrassl

section SymmetricFunctionPolya

open MvPowerSeries Finset

noncomputable section

attribute [local instance] arrowAction

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Cycle indicators (Definition 7.24.1) -/

section CycleIndicator

variable (R : Type*) [CommRing R]

/-- The augmented cycle indicator `Z̃_K = ∑_{w ∈ K} p_{ρ(w)}` of a set `K` of permutations of
`S` (Definition 7.24.1, p. 390). -/
def augCycleIndicator (K : Finset (Equiv.Perm S)) : MvPowerSeries ℕ R :=
  ∑ w ∈ K, psumPartFun R w.partition

/-- The cycle indicator `Z_K = (1/#K) Z̃_K` of a set `K` of permutations of `S`
(Definition 7.24.1, p. 390). For `K = ∅`, where the book's `1/#K` is undefined, it is `0`. -/
def cycleIndicatorOf (K : Finset (Equiv.Perm S)) : MvPowerSeries ℕ ℚ :=
  (K.card : ℚ)⁻¹ • augCycleIndicator ℚ K

end CycleIndicator

/-! ### Colorings and the pattern inventory (pp. 391-392) -/

/-- The pattern inventory `F_G = ∑_{𝒪 ∈ X^S/G} x^𝒪` of a permutation group `G` of `S`
(p. 392), defined coefficientwise: the coefficient of `x^d` is the number of orbits of `G` on
the colorings `S → ℕ` that contain a coloring of weight `x^d`. The action is `arrowAction`,
`(w • f)(s) = f(w⁻¹ s)`; the book's `(w · f)(s) = f(w · s)` has the same orbits. -/
def patternInventory (G : Subgroup (Equiv.Perm S)) : MvPowerSeries ℕ ℚ :=
  fun d => (Nat.card {o : MulAction.orbitRel.Quotient G (S → ℕ) //
    ∃ f : S → ℕ, Quotient.mk _ f = o ∧ funContent f = d} : ℚ)

end

end SymmetricFunctionPolya

/-! ## Chapter 7 appendices -/

section YoungTableauInsertion

open MvPowerSeries Finsupp Finset

/-! ### Two alphabets -/

section RSK

/-- Iterated row insertion of a word: `((∅ ← v₁) ← v₂) ← ⋯`. -/
def insertWord (v : List ℕ) : List (List ℕ) := v.foldl rowInsert []

end RSK

end YoungTableauInsertion

section YoungTableauReading

open CategoryTheory Finset

universe u v

/-! ### `f^λ > 0` -/

/-- The number of cells of `s` strictly before `c` in the row-by-row (lexicographic) order. -/
def lexRank (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : ℕ :=
  #{d ∈ s | toLex d < toLex c}

/-- `lexRank s` is strictly monotone on `s` for the lexicographic order. -/
theorem lexRank_lt_lexRank {s : Finset (ℕ × ℕ)} {c d : ℕ × ℕ} (hc : c ∈ s)
    (h : toLex c < toLex d) : lexRank s c < lexRank s d :=
  sorry

/-- The row-reading tableau of shape `λ`: the cells are filled `0, 1, 2, …` row by row. -/
def rowReadingTableau (lam : YoungDiagram) : SemistandardYoungTableau lam where
  entry i j := if (i, j) ∈ lam then lexRank lam.cells (i, j) else 0
  row_weak' := by
    intro i j1 j2 hj h2
    have h1 : (i, j1) ∈ lam := lam.up_left_mem le_rfl hj.le h2
    rw [if_pos h1, if_pos h2]
    refine (lexRank_lt_lexRank h1 ?_).le
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, hj⟩
  col_strict' := by
    intro i1 i2 j hi h2
    have h1 : (i1, j) ∈ lam := lam.up_left_mem hi.le le_rfl h2
    rw [if_pos h1, if_pos h2]
    refine lexRank_lt_lexRank h1 ?_
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl hi
  zeros' := by
    intro i j h
    rw [if_neg h]

end YoungTableauReading

section YoungTableauKnuth

open Finset

/-! ### Reading words and Knuth equivalence -/

/-- The reading word of a tableau given by its rows (top row first): the rows read from the
bottom row to the top row, each from left to right. -/
def readingWord (T : List (List ℕ)) : List ℕ := T.reverse.flatten

/-- An elementary Knuth move: for letters `a < b < c`, replace the factor `b c a` by `b a c`,
or the factor `a c b` by `c a b`, anywhere in a word. -/
def KnuthMove (u v : List ℕ) : Prop :=
  ∃ x y : List ℕ, ∃ a b c : ℕ, a < b ∧ b < c ∧
    ((u = x ++ [b, c, a] ++ y ∧ v = x ++ [b, a, c] ++ y) ∨
      (u = x ++ [a, c, b] ++ y ∧ v = x ++ [c, a, b] ++ y))

/-- Knuth equivalence: the equivalence relation generated by the elementary Knuth moves. -/
def KnuthEquiv : List ℕ → List ℕ → Prop := Relation.EqvGen KnuthMove

end YoungTableauKnuth

section YoungTableauRestrictRows

/-! ### A tableau is determined by the Knuth class of its reading word -/

/-- The tableau of the entries `< n` of a tableau. -/
def restrictRows (n : ℕ) (T : List (List ℕ)) : List (List ℕ) :=
  (T.map fun t => t.filter (· < n)).takeWhile fun r => !r.isEmpty

end YoungTableauRestrictRows

section YoungTableauSkewFilling

open MvPolynomial

section SharedA1

open Finset

/-- The one-line word `w_1 ⋯ w_n` of a permutation `w ∈ 𝔖_n`: the list `w 0, …, w (n - 1)` of
its values (`0, …, n - 1`, the book's `1, …, n`). -/
def oneLineWord {n : ℕ} (w : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun j => ((w j : Fin n) : ℕ)

/-- A filling of a finite set of cells (`0`-indexed `(row, column)`, row `0` on top) by natural
numbers: the carrier of the skew tableaux of Appendix 1. The entry function is `0` off the cells,
so two fillings with the same cells and the same entries on them are equal. -/
@[ext]
structure SkewFilling where
  /-- The cells of the filling. -/
  cells : Finset (ℕ × ℕ)
  /-- `entry c` is the entry in the cell `c`. -/
  entry : ℕ × ℕ → ℕ
  /-- The entry function vanishes off the cells. -/
  entry_eq_zero : ∀ c ∉ cells, entry c = 0

namespace SkewFilling

/-- The filling of the cells `S` by `f`, made `0` off `S`. -/
def mk' (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) : SkewFilling where
  cells := S
  entry c := if c ∈ S then f c else 0
  entry_eq_zero _ hc := if_neg hc

/-- A semistandard tableau of skew shape `λ/μ` (Chapter 7's `SkewSemistandardYoungTableau`) as
the filling of the cells of `λ/μ` by its entries. -/
def ofSkewSSYT {lam mu : YoungDiagram} (T : SkewSemistandardYoungTableau lam mu) :
    SkewFilling :=
  mk' (lam.cells \ mu.cells) fun c => T c.1 c.2

/-- A semistandard tableau of straight shape `λ` (Mathlib's `SemistandardYoungTableau`) as the
filling of the cells of `λ` by its entries. -/
def ofSSYT {lam : YoungDiagram} (T : SemistandardYoungTableau lam) : SkewFilling :=
  mk' lam.cells fun c => T c.1 c.2

/-- The reading word `reading(T)` of a (skew) tableau (Definition A1.1.5, p. 415): its entries,
the rows concatenated from the bottom row to the top row, each row read from left to right. -/
def readingWord (F : SkewFilling) : List ℕ :=
  (List.range (F.cells.sup Prod.fst + 1)).reverse.flatMap fun i =>
    ((List.range (F.cells.sup Prod.snd + 1)).filter fun j => decide ((i, j) ∈ F.cells)).map
      fun j => F.entry (i, j)

/-- A tableau has a straight shape (p. 415) if its shape is a Young diagram: its cells form a
lower set of `ℕ × ℕ`. -/
def IsStraight (F : SkewFilling) : Prop :=
  IsLowerSet (F.cells : Set (ℕ × ℕ))

/-- The smallest inner shape of a filling: the cells weakly above and to the left of some cell of
the filling that are not cells of it (for a tableau of shape `λ/μ` these are cells of `μ`). -/
def innerShape (F : SkewFilling) : Finset (ℕ × ℕ) :=
  (F.cells.biUnion fun c => range (c.1 + 1) ×ˢ range (c.2 + 1)) \ F.cells

/-- The partial tableau of the entries `a ≤ x < b` of a filling (pp. 428, 433): its cells holding
such an entry, with the same entries. -/
def restrictEntries (F : SkewFilling) (a b : ℕ) : SkewFilling :=
  mk' (F.cells.filter fun c => a ≤ F.entry c ∧ F.entry c < b) F.entry

end SkewFilling

/-- A finite set of cells is a skew shape if it is `λ/μ`, the cells of a Young diagram `λ` not in a
Young diagram `μ ⊆ λ`. -/
def IsSkewShape (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ lam mu : YoungDiagram, mu ≤ lam ∧ S = lam.cells \ mu.cells

/-- A box marked `•` (Definition A1.2.1, pp. 419-420) for the skew shape `S`: a box `b ∉ S` whose
lower or right edge is shared with a box of `S`, such that `{b} ∪ S` is a skew shape. -/
def IsInnerBox (S : Finset (ℕ × ℕ)) (b : ℕ × ℕ) : Prop :=
  b ∉ S ∧ ((b.1 + 1, b.2) ∈ S ∨ (b.1, b.2 + 1) ∈ S) ∧ IsSkewShape (insert b S)

/-- A box marked `∘` (Definition A1.2.1, pp. 419-420) for the skew shape `S`: a box `b ∉ S` whose
upper or left edge is shared with a box of `S`, such that `{b} ∪ S` is a skew shape. -/
def IsOuterBox (S : Finset (ℕ × ℕ)) (b : ℕ × ℕ) : Prop :=
  b ∉ S ∧ ((0 < b.1 ∧ (b.1 - 1, b.2) ∈ S) ∨ (0 < b.2 ∧ (b.1, b.2 - 1) ∈ S)) ∧
    IsSkewShape (insert b S)

/-- The sliding process of an inner slide (p. 420), with the hole at `c` and at most `k` moves
left: of the boxes of `S` to the right of and below the hole, the one with the smaller entry moves
into the hole, and the hole moves to its box; it stops when neither box is in `S`. The result is
the final hole and the moved entries. -/
def innerSlideAux (S : Finset (ℕ × ℕ)) : ℕ → ℕ × ℕ → (ℕ × ℕ → ℕ) → (ℕ × ℕ) × (ℕ × ℕ → ℕ)
  | 0, c, f => (c, f)
  | k + 1, c, f =>
    if (c.1, c.2 + 1) ∈ S then
      if (c.1 + 1, c.2) ∈ S ∧ f (c.1 + 1, c.2) < f (c.1, c.2 + 1) then
        innerSlideAux S k (c.1 + 1, c.2) (Function.update f c (f (c.1 + 1, c.2)))
      else innerSlideAux S k (c.1, c.2 + 1) (Function.update f c (f (c.1, c.2 + 1)))
    else if (c.1 + 1, c.2) ∈ S then
      innerSlideAux S k (c.1 + 1, c.2) (Function.update f c (f (c.1 + 1, c.2)))
    else (c, f)

/-- The sliding process of an outer slide (p. 420, "completely analogous"), with the hole at `c`
and at most `k` moves left: of the boxes of `S` to the left of and above the hole, the one with the
larger entry moves into the hole, and the hole moves to its box; it stops when neither box is in
`S`. The result is the final hole and the moved entries. -/
def outerSlideAux (S : Finset (ℕ × ℕ)) : ℕ → ℕ × ℕ → (ℕ × ℕ → ℕ) → (ℕ × ℕ) × (ℕ × ℕ → ℕ)
  | 0, c, f => (c, f)
  | k + 1, c, f =>
    if 0 < c.2 ∧ (c.1, c.2 - 1) ∈ S then
      if (0 < c.1 ∧ (c.1 - 1, c.2) ∈ S) ∧ f (c.1, c.2 - 1) < f (c.1 - 1, c.2) then
        outerSlideAux S k (c.1 - 1, c.2) (Function.update f c (f (c.1 - 1, c.2)))
      else outerSlideAux S k (c.1, c.2 - 1) (Function.update f c (f (c.1, c.2 - 1)))
    else if 0 < c.1 ∧ (c.1 - 1, c.2) ∈ S then
      outerSlideAux S k (c.1 - 1, c.2) (Function.update f c (f (c.1 - 1, c.2)))
    else (c, f)

/-- The run of the jeu de taquin slide of `F` into the box `b`: the inner sliding process when a
box of `F` lies to the right of or below `b`, the outer one otherwise. At most `#F` moves happen,
since the hole visits distinct boxes of `F`. -/
def slideRun (F : SkewFilling) (b : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ → ℕ) :=
  if (b.1 + 1, b.2) ∈ F.cells ∨ (b.1, b.2 + 1) ∈ F.cells then
    innerSlideAux F.cells F.cells.card b F.entry
  else outerSlideAux F.cells F.cells.card b F.entry

/-- The box vacated at the end of the jeu de taquin slide of `F` into `b`. -/
def slideHole (F : SkewFilling) (b : ℕ × ℕ) : ℕ × ℕ :=
  (slideRun F b).1

/-- The jeu de taquin slide `jdt_b(T)` of a tableau into a box `b` marked `•` or `∘` (p. 420):
the filling of `{b} ∪ λ/μ` minus the box vacated at the end, with the entries moved along the
sliding path. -/
def jdtSlide (F : SkewFilling) (b : ℕ × ℕ) : SkewFilling :=
  SkewFilling.mk' ((insert b F.cells).erase (slideHole F b)) (slideRun F b).2

/-- `G` is obtained from `F` by one jeu de taquin slide into a box marked `•` or `∘`. -/
def IsJdtSlide (F G : SkewFilling) : Prop :=
  ∃ b, (IsInnerBox F.cells b ∨ IsOuterBox F.cells b) ∧ G = jdtSlide F b

/-- Jeu de taquin equivalence `T ~jdt T'` (Definition A1.2.2, p. 420): `T'` is obtained from `T`
by a sequence of jeu de taquin slides. -/
def JdtEquiv : SkewFilling → SkewFilling → Prop :=
  Relation.ReflTransGen IsJdtSlide

/-- One rectification step: the slide into the lexicographically largest cell of the smallest
inner shape (a corner of it), or nothing when the inner shape is empty. -/
def rectifyStep (F : SkewFilling) : SkewFilling :=
  if h : F.innerShape.Nonempty then
    jdtSlide F (ofLex ((F.innerShape.image toLex).max' (h.image _)))
  else F

/-- The rectification `jdt(T)` of a (skew) tableau (p. 421): the tableau obtained by sliding into
the boxes of its smallest inner shape, one at a time, each time into the lexicographically largest
one. By Theorem A1.2.4 it is the unique straight-shape tableau jeu de taquin equivalent to `T`,
the book's definition of `jdt(T)`. -/
def rectify (F : SkewFilling) : SkewFilling :=
  rectifyStep^[F.innerShape.card] F

end SharedA1

noncomputable section SharedA2

open Module

variable {n : ℕ}

/-- The entries of `g ∈ GL(n, ℂ)`, as the point of `ℂ^{n × n}` at which polynomials in the matrix
entries are evaluated. -/
def glEntries (g : GL (Fin n) ℂ) : Fin n × Fin n → ℂ :=
  fun ij => (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2

/-- The diagonal matrix `diag(θ_1, …, θ_n) ∈ GL(n, ℂ)` of `θ ∈ (ℂ*)^n`. -/
def diagGL (θ : Fin n → ℂˣ) : GL (Fin n) ℂ :=
  Units.map (Matrix.diagonalRingHom (Fin n) ℂ).toMonoidHom (MulEquiv.piUnits.symm θ)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A representation `φ` of `GL(n, ℂ)` on `V` is polynomial (p. 440): every matrix coefficient
`A ↦ f(φ(A) v)` (`v ∈ V`, `f ∈ V*`) is a polynomial in the entries of `A`. For a
finite-dimensional `V` this says that, in any ordered basis of `V`, the entries of `φ(A)` are
polynomials in the entries of `A`. -/
def IsPolynomialRep (ρ : Representation ℂ (GL (Fin n) ℂ) V) : Prop :=
  ∀ (v : V) (f : Module.Dual ℂ V), ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ g : GL (Fin n) ℂ, f (ρ g v) = MvPolynomial.eval (glEntries g) p

/-- The defining representation of `GL(n, ℂ)` (Example A2.2, p. 441): `φ(A) = A`, acting on
`ℂ^n` by matrix multiplication. -/
def stdRep (n : ℕ) : Representation ℂ (GL (Fin n) ℂ) (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ)).toMonoidHom.comp
    (Units.coeHom _)

/-- The Laurent polynomials `ℂ[x_1^{±1}, …, x_n^{±1}]`: finitely supported `ℂ`-combinations of the
monomials `x^a = x_1^{a_1} ⋯ x_n^{a_n}`, `a ∈ ℤ^n`. -/
abbrev LaurentMv (n : ℕ) : Type := AddMonoidAlgebra ℂ (Fin n →₀ ℤ)

/-- The value `θ^a = θ_1^{a_1} ⋯ θ_n^{a_n}` of the Laurent monomial `x^a` at `θ ∈ (ℂ*)^n`. -/
def monoEval (θ : Fin n → ℂˣ) (a : Fin n →₀ ℤ) : ℂ :=
  ((∏ i, θ i ^ a i : ℂˣ) : ℂ)

/-- A polynomial in `x_1, …, x_n` as a Laurent polynomial: the algebra map sending each monomial
`x^a` (`a ∈ ℕ^n`) to the same monomial with exponents in `ℤ`. -/
def toLaurentMv (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] LaurentMv n :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) : (Fin n →₀ ℕ) →+ (Fin n →₀ ℤ))

/-- `θ` lists the eigenvalues of the matrix `A`, with multiplicity (pp. 441-442): the multiset of
the `θ_i` is the multiset of roots of the characteristic polynomial of `A`. (The eigenvalues of an
invertible matrix are nonzero, so `θ ∈ (ℂ*)^n`.) -/
def AreEigenvalues (A : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℂˣ) : Prop :=
  (Finset.univ.val.map fun i => (θ i : ℂ)) = A.charpoly.roots

/-- `M` is a weight multiset `M_φ` of the representation `φ` (Proposition A2.3, p. 442): a
multiset of Laurent monomials `x^a` such that, whenever `θ_1, …, θ_n` are the eigenvalues of
`A ∈ GL(n, ℂ)`, the eigenvalues of `φ(A)`, with multiplicity, are the `θ^a`, `x^a ∈ M`. -/
def IsWeightMultiset [FiniteDimensional ℂ V] (ρ : Representation ℂ (GL (Fin n) ℂ) V)
    (M : Multiset (Fin n →₀ ℤ)) : Prop :=
  ∀ (g : GL (Fin n) ℂ) (θ : Fin n → ℂˣ), AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ →
    (LinearMap.charpoly (ρ g)).roots = M.map (monoEval θ)

/-- The weight space of weight `a ∈ ℤ^n` of the diagonal torus in a representation `φ`: the
vectors `v` with `φ(diag θ) v = θ^a v` for every `θ ∈ (ℂ*)^n`. -/
def torusWeightSpace (ρ : Representation ℂ (GL (Fin n) ℂ) V) (a : Fin n →₀ ℤ) :
    Submodule ℂ V :=
  ⨅ θ : Fin n → ℂˣ, Module.End.eigenspace (ρ (diagGL θ)) (monoEval θ a)

open Classical in
/-- The character `char φ` of a representation `φ` of `GL(n, ℂ)` ((A2.153), p. 442): the Laurent
polynomial `∑_a (dim V_a) x^a`, `V_a` the weight space of weight `a` of the diagonal torus. For a
rational `φ` the weights, counted with these dimensions, form the multiset `M_φ` of
Proposition A2.3, so this is the book's `∑_{x^a ∈ M_φ} x^a`. (Only finitely many `V_a` are nonzero
when `V` is finite-dimensional; the `0` branch is never taken.) -/
def charLaurent (ρ : Representation ℂ (GL (Fin n) ℂ) V) : LaurentMv n :=
  if h : (Function.support fun a => (finrank ℂ (torusWeightSpace ρ a) : ℂ)).Finite then
    AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ h)
  else 0

end SharedA2

end YoungTableauSkewFilling

section YoungTableauKnuthTransformation

/-- A Knuth transformation (Definition A1.1.3, p. 414): `v` is obtained from `u` by one of the
four transformations `⋯acb⋯ → ⋯cab⋯`, `⋯cab⋯ → ⋯acb⋯`, `⋯bac⋯ → ⋯bca⋯`, `⋯bca⋯ → ⋯bac⋯` of
(A1.124), `a < b < c`, all other entries intact: an elementary Knuth move (`bca → bac` or
`acb → cab`) from `u` to `v` or from `v` to `u`. Stated for all words; a permutation of `𝔖_n` is
its one-line word `oneLineWord w` (values `0, …, n - 1`, the book's `1, …, n`). -/
def IsKnuthTransformation (u v : List ℕ) : Prop :=
  KnuthMove u v ∨ KnuthMove v u

end YoungTableauKnuthTransformation

section YoungTableauJeuDeTaquin

open Finset

namespace SkewFilling

/-- A (skew) tableau (p. 419): a filling whose cells form a skew shape `λ/μ`, whose rows strictly
increase from left to right and whose columns strictly increase from top to bottom, with distinct
entries. Row and column increase are stated for all pairs of cells in a row (column), not only for
adjacent ones; since the rows and columns of a skew shape are intervals, the two readings agree. -/
structure IsTableau (F : SkewFilling) : Prop where
  /-- The cells form a skew shape. -/
  isSkewShape : IsSkewShape F.cells
  /-- The rows strictly increase from left to right. -/
  row_lt : ∀ i j j', (i, j) ∈ F.cells → (i, j') ∈ F.cells → j < j' →
    F.entry (i, j) < F.entry (i, j')
  /-- The columns strictly increase from top to bottom. -/
  col_lt : ∀ i i' j, (i, j) ∈ F.cells → (i', j) ∈ F.cells → i < i' →
    F.entry (i, j) < F.entry (i', j)
  /-- The entries on the cells are distinct. -/
  injOn : Set.InjOn F.entry F.cells

/-- A standard (skew) tableau (p. 413): a tableau with `N` cells whose entries are `0, …, N - 1`
(the book's `1, …, N`). -/
def IsStandard (F : SkewFilling) : Prop :=
  F.IsTableau ∧ F.cells.image F.entry = range F.cells.card

/-- A row list `T` (Chapter 7's tableaux, e.g. the output of `rsk`; top row first) as a filling:
the cell `(i, j)` holds the `j`-th entry of the `i`-th row, for `i` less than the number of rows
and `j` less than the length of row `i`. -/
def ofRows (T : List (List ℕ)) : SkewFilling :=
  mk' ((range T.length).biUnion fun i => (range (T.getD i []).length).image fun j => (i, j))
    fun c => (T.getD c.1 []).getD c.2 0

/-- The transpose `Tᵗ` of a filling (p. 428): the cell `(i, j)` holds the entry of `(j, i)`. -/
def transpose (F : SkewFilling) : SkewFilling where
  cells := F.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding
  entry c := F.entry c.swap
  entry_eq_zero _ hc := F.entry_eq_zero _ fun h => hc (mem_map_equiv.mpr h)

end SkewFilling

/-- The skew tableau `T_w` of a permutation `w = w_1 ⋯ w_n` (p. 422): the letters `w_1, …, w_n`
on an antidiagonal, `w_1` in the bottom left, `w_n` in the top right. The `0`-indexed letter
`w k` sits in the cell `(n - 1 - k, k)`, so the reading word of `T_w` is the one-line word of
`w`. -/
def antidiagonalOfPerm {n : ℕ} (w : Equiv.Perm (Fin n)) : SkewFilling :=
  SkewFilling.mk' (univ.image fun k : Fin n => (n - 1 - (k : ℕ), (k : ℕ)))
    fun c => if h : c.2 < n then ((w ⟨c.2, h⟩ : Fin n) : ℕ) else 0

/-- The tableau after the first `k` slides of the sequence `bs` (p. 422): `F` slid into
`bs[0], …, bs[k - 1]` in turn (all of `bs` once `k ≥ bs.length`). -/
def slideSeq (F : SkewFilling) (bs : List (ℕ × ℕ)) (k : ℕ) : SkewFilling :=
  (bs.take k).foldl jdtSlide F

/-- The shape at the vertex `(k, j)` of the jeu de taquin growth diagram (pp. 422-424) of the
tableau `F` of shape `λ/μ` and the slide sequence `bs`: after `k` slides, the inner shape
`μ \ {bs[0], …, bs[k - 1]}` together with the cells of the current tableau holding an entry
`< j` (the entries `0, …, j - 1`, the book's `1, …, j`). -/
def jdtGrowth (mu : Finset (ℕ × ℕ)) (F : SkewFilling) (bs : List (ℕ × ℕ)) (k j : ℕ) :
    Finset (ℕ × ℕ) :=
  (mu \ (bs.take k).toFinset) ∪
    (slideSeq F bs k).cells.filter fun c => (slideSeq F bs k).entry c < j

/-- `bs` is a valid sequence of inner slides into the boxes of the Young diagram `μ` (p. 422):
each `bs[k]` is a box of `μ_k = μ \ {bs[0], …, bs[k - 1]}` whose removal leaves a Young diagram,
that is, a corner of `μ_k`. (A corner of `μ_k` with no box of the tableau to its right or below
it is allowed: the slide into it moves nothing.) -/
def IsInnerSlideSeq (mu : Finset (ℕ × ℕ)) (bs : List (ℕ × ℕ)) : Prop :=
  ∀ k (h : k < bs.length), bs[k] ∈ mu \ (bs.take k).toFinset ∧
    IsLowerSet (((mu \ (bs.take k).toFinset).erase bs[k] : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))

/-- The (skew) tableau encoded by a chain of shapes `c 0 ⊆ c 1 ⊆ ⋯ ⊆ c m` (p. 423): the cells of
`c m \ c 0`, the cell added in the step from `c k` to `c (k + 1)` holding `k` (the book's
`k + 1`). The entry of a cell `x` is the number of `k < m` with `x ∉ c (k + 1)`. -/
def ofChain (c : ℕ → Finset (ℕ × ℕ)) (m : ℕ) : SkewFilling :=
  SkewFilling.mk' (c m \ c 0) fun x => ((range m).filter fun k => x ∉ c (k + 1)).card

/-! ### The Schützenberger involution (Definition A1.2.8) -/

/-- The operator `Δ` (Definition A1.2.8, p. 425) on a standard tableau `Q` of straight shape:
remove the box `(0, 0)` holding the smallest entry, decrease the remaining entries by `1`, and
slide the resulting skew tableau into `(0, 0)`. -/
def delta (Q : SkewFilling) : SkewFilling :=
  jdtSlide (SkewFilling.mk' (Q.cells.erase (0, 0)) fun c => Q.entry c - 1) (0, 0)

/-- The evacuation `evac(Q)` of a standard tableau `Q` of straight shape with `n` cells
(Definition A1.2.8, (A1.137), pp. 425-426): the tableau encoded by the chain of shapes
`∅, Δ^{n-1}(Q), …, Δ(Q), Q`, the `k`-th shape being that of `Δ^{n-k}(Q)`. -/
def evac (Q : SkewFilling) : SkewFilling :=
  ofChain (fun k => (delta^[Q.cells.card - k] Q).cells) Q.cells.card

/-- The permutation `w^♯ = (n+1-w_n) ⋯ (n+1-w_1)` of `w = w_1 ⋯ w_n ∈ 𝔖_n` (p. 427), written as
`w^♯ = w_0 w w_0` with `w_0 = n (n - 1) ⋯ 1` the reversal `Fin.revPerm`; on `0`-indexed values,
`w^♯ k = n - 1 - w (n - 1 - k)`. -/
def permSharp {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * w * Fin.revPerm

end YoungTableauJeuDeTaquin

section YoungTableauLittlewoodRichardson

open Finset

variable {lam mu : YoungDiagram}

/-! ### Reverse reading words and Littlewood-Richardson tableaux -/

/-- The reverse reading word of a tableau of shape `λ/μ` (p. 432): its reading word
(Definition A1.1.5) read backwards, i.e. the rows from the top row down, each row read from right
to left. -/
def revReadingWord (T : SkewSemistandardYoungTableau lam mu) : List ℕ :=
  (SkewFilling.ofSkewSSYT T).readingWord.reverse

/-- A Littlewood-Richardson tableau (filling) of shape `λ/μ` and type `ν ⊢ n` (Example A1.3.4,
p. 432): a semistandard tableau of shape `λ/μ` and type `ν` whose reverse reading word is a lattice
permutation. The letter `k` (the book's `k + 1`) occurs `ν_{k+1}` times, so the reverse reading
word has exactly `n` letters and is read as a word `Fin n → ℕ`. -/
def IsLRTableau {n : ℕ} (nu : n.Partition) (T : SkewSemistandardYoungTableau lam mu) : Prop :=
  (∀ k, T.content k = partitionPart nu k) ∧
    (fun i : Fin n => (revReadingWord T).getD i 0) ∈ latticeWords nu

/-! ### The partial sums `N_i` and the tableau `P_ν` -/

/-- The partial sums `N_i = ν_1 + ⋯ + ν_i` of the row lengths of a shape `ν` (p. 433), with
`N_0 = 0`. Row `i` of `P_ν` holds the entries `N_i, …, N_{i+1} - 1` (the book's
`N_i + 1, …, N_{i+1}`), and `N_{i+1} = N_i` once `i` is at least the number of rows. -/
def rowStart (nu : YoungDiagram) (i : ℕ) : ℕ :=
  ∑ r ∈ range i, nu.rowLen r

/-- The standard tableau `P_ν` of shape `ν` (p. 433), as a filling: the entries `0, 1, …, n - 1`
(the book's `1, …, n`) placed in the cells of `ν` row by row, beginning with the top row. -/
def rowFilling (nu : YoungDiagram) : SkewFilling :=
  SkewFilling.ofSSYT (rowReadingTableau nu)

/-! ### Standardization -/

namespace SkewSemistandardYoungTableau

/-- The key of a cell `c = (i, j)` in the standardization of `T`: its entry, then its column, in
the lexicographic order. -/
def stdKey (T : SkewSemistandardYoungTableau lam mu) (c : ℕ × ℕ) : ℕ ×ₗ ℕ :=
  toLex (T c.1 c.2, c.2)

/-- A cell of `λ/μ` to the right of a cell of `λ/μ` in the same row has a larger key. -/
theorem stdKey_lt_of_row (T : SkewSemistandardYoungTableau lam mu) {i j₁ j₂ : ℕ}
    (hj : j₁ < j₂) (h₂ : (i, j₂) ∈ lam) (h₁ : (i, j₁) ∉ mu) :
    T.stdKey (i, j₁) < T.stdKey (i, j₂) :=
  sorry

/-- A cell of `λ/μ` below a cell of `λ/μ` in the same column has a larger key. -/
theorem stdKey_lt_of_col (T : SkewSemistandardYoungTableau lam mu) {i₁ i₂ j : ℕ}
    (hi : i₁ < i₂) (h₂ : (i₂, j) ∈ lam) (h₁ : (i₁, j) ∉ mu) :
    T.stdKey (i₁, j) < T.stdKey (i₂, j) :=
  sorry

/-- The number of cells of `s` with a smaller key than `c` is monotone in the key of `c`. -/
theorem card_filter_stdKey_le (T : SkewSemistandardYoungTableau lam mu)
    (s : Finset (ℕ × ℕ)) {c d : ℕ × ℕ} (h : T.stdKey c < T.stdKey d) :
    #{e ∈ s | T.stdKey e < T.stdKey c} ≤ #{e ∈ s | T.stdKey e < T.stdKey d} :=
  sorry

/-- The number of cells of `s` with a smaller key than `c` is strictly monotone on `s`. -/
theorem card_filter_stdKey_lt (T : SkewSemistandardYoungTableau lam mu)
    {s : Finset (ℕ × ℕ)} {c d : ℕ × ℕ} (hc : c ∈ s) (h : T.stdKey c < T.stdKey d) :
    #{e ∈ s | T.stdKey e < T.stdKey c} < #{e ∈ s | T.stdKey e < T.stdKey d} :=
  sorry

/-- The standardization `st(L)` of a semistandard tableau `L` of shape `λ/μ` (Definition A1.3.5,
p. 433): the entries `k` of `L` (the book's `k + 1`) are replaced, from left to right within the
horizontal strip they form, by consecutive numbers following those used for the smaller entries.
The entry of a cell `c` of `λ/μ` is the number of cells `d` of `λ/μ` with
`(L d, column of d) < (L c, column of c)` lexicographically, and `0` off `λ/μ`. -/
def standardization (L : SkewSemistandardYoungTableau lam mu) :
    SkewSemistandardYoungTableau lam mu where
  inner_le := L.inner_le
  entry i j :=
    if (i, j) ∈ lam.cells \ mu.cells then
      #{d ∈ lam.cells \ mu.cells | L.stdKey d < L.stdKey (i, j)}
    else 0
  row_weak' := by
    intro i j₁ j₂ hj h₂ h₁
    have h₁' : (i, j₁) ∈ lam := lam.up_left_mem le_rfl hj.le h₂
    have h₂' : (i, j₂) ∉ mu := fun h => h₁ (mu.up_left_mem le_rfl hj.le h)
    rw [if_pos (by simpa using ⟨h₁', h₁⟩), if_pos (by simpa using ⟨h₂, h₂'⟩)]
    exact L.card_filter_stdKey_le _ (L.stdKey_lt_of_row hj h₂ h₁)
  col_strict' := by
    intro i₁ i₂ j hi h₂ h₁
    have h₁' : (i₁, j) ∈ lam := lam.up_left_mem hi.le le_rfl h₂
    have h₂' : (i₂, j) ∉ mu := fun h => h₁ (mu.up_left_mem hi.le le_rfl h)
    have hc : (i₁, j) ∈ lam.cells \ mu.cells := by simpa using ⟨h₁', h₁⟩
    rw [if_pos hc, if_pos (by simpa using ⟨h₂, h₂'⟩)]
    exact L.card_filter_stdKey_lt hc (L.stdKey_lt_of_col hi h₂ h₁)
  zeros' := by
    intro i j h
    rw [if_neg]
    rcases h with h | h <;> simp [h]

end SkewSemistandardYoungTableau

/-! ### Boxes weakly northwest and southwest of each other -/

/-- A box `a` is (weakly) northwest of a box `b` (p. 434): `a` is in a row above `b` or in the
same row, and in a column to the left of `b` or in the same column. -/
def IsWeaklyNW (a b : ℕ × ℕ) : Prop :=
  a.1 ≤ b.1 ∧ a.2 ≤ b.2

/-- A box `a` is (weakly) southwest of a box `b` (p. 434, "in a similar fashion"): `a` is in a
row below `b` or in the same row, and in a column to the left of `b` or in the same column. -/
def IsWeaklySW (a b : ℕ × ℕ) : Prop :=
  b.1 ≤ a.1 ∧ a.2 ≤ b.2

/-! ### Mutually inverse words -/

/-- The words `u` and `v` are permutations inverse to each other (Theorem A1.3.9, p. 435): both
have some length `N`, the letters of `u` lie in `{0, …, N - 1}` (the book's `1, …, N`), and
`v_{u_i} = i` for every position `i`. Then `u` is a permutation of `0, …, N - 1` and `v` is its
inverse. (For the reverse reading words of two standard tableaux with `N` cells each, the
condition on the letters of `u` holds automatically.) -/
def AreInverseWords (u v : List ℕ) : Prop :=
  u.length = v.length ∧ (∀ i < u.length, u.getD i 0 < u.length) ∧
    ∀ i < u.length, v.getD (u.getD i 0) 0 = i

/-! ### Berenstein-Zelevinsky patterns -/

/-- The vector `l` of (A1.151), p. 436: `l_i = λ_{r-i} - λ_{r-i+1}` for the book's indices
`i = 1, …, r - 1` (with `λ_j` = `partitionPart lam (j - 1)`). -/
def bzL {N : ℕ} (r : ℕ) (lam : N.Partition) (i : ℕ) : ℕ :=
  partitionPart lam (r - i - 1) - partitionPart lam (r - i)

/-- The vectors `m` and `n` of (A1.151), p. 436: `m_i = μ_i - μ_{i+1}` for the book's indices
`i = 1, …, r - 1` (with `μ_j` = `partitionPart mu (j - 1)`); `n` is `bzM nu`. -/
def bzM {N : ℕ} (mu : N.Partition) (i : ℕ) : ℕ :=
  partitionPart mu (i - 1) - partitionPart mu i

/-- The entry `y_{ijk}` of an array indexed by `{(i, j, k) : 0 ≤ i, j, k < r, i + j + k = r}`,
read as `0` off the index set. -/
def bzAt {r : ℕ}
    (y : {x : ℕ × ℕ × ℕ // x.1 < r ∧ x.2.1 < r ∧ x.2.2 < r ∧ x.1 + x.2.1 + x.2.2 = r} → ℤ)
    (i j k : ℕ) : ℤ :=
  if h : i < r ∧ j < r ∧ k < r ∧ i + j + k = r then y ⟨(i, j, k), h⟩ else 0

/-- A Berenstein-Zelevinsky pattern of type `(r, l, m, n)` (Definition A1.3.10, pp. 436-437):
integers `y_{ijk}`, `i, j, k < r`, `i + j + k = r`, such that for `1 ≤ c < r` the lines `i = c`
(read from `k = 0`), `j = c` (from `i = 0`) and `k = c` (from `j = 0`) sum to `l_{r-c}`,
`m_{r-c}` and `n_{r-c}`, and every partial sum along them, read from that end, is nonnegative
(the arrows of Figure A1-15). `l, m, n` are indexed by the book's `1, …, r - 1`. -/
def IsBZPattern (r : ℕ) (l m n : ℕ → ℕ)
    (y : {x : ℕ × ℕ × ℕ // x.1 < r ∧ x.2.1 < r ∧ x.2.2 < r ∧ x.1 + x.2.1 + x.2.2 = r} → ℤ) :
    Prop :=
  ∀ c, 1 ≤ c → c < r →
    (∑ t ∈ range (r - c + 1), bzAt y c (r - c - t) t = l (r - c) ∧
      ∀ s ≤ r - c, 0 ≤ ∑ t ∈ range (s + 1), bzAt y c (r - c - t) t) ∧
    (∑ t ∈ range (r - c + 1), bzAt y t c (r - c - t) = m (r - c) ∧
      ∀ s ≤ r - c, 0 ≤ ∑ t ∈ range (s + 1), bzAt y t c (r - c - t)) ∧
    (∑ t ∈ range (r - c + 1), bzAt y (r - c - t) t c = n (r - c) ∧
      ∀ s ≤ r - c, 0 ≤ ∑ t ∈ range (s + 1), bzAt y (r - c - t) t c)

end YoungTableauLittlewoodRichardson

section GLRepresentation

open MvPolynomial Module

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ## Rational, homogeneous and completely reducible representations of `GL(n, ℂ)` -/

/-- A representation `φ` of `GL(n, ℂ)` on `V` is rational (p. 440): every matrix coefficient
`A ↦ f(φ(A) v)` (`v ∈ V`, `f ∈ V*`) is a rational function `p/q` of the entries of `A`, with the
denominator `q` nonvanishing on all of `GL(n, ℂ)`. For a finite-dimensional `V` this says that,
in any ordered basis of `V`, the entries of `φ(A)` are rational functions of the entries of `A`. -/
def IsRationalRep (ρ : Representation ℂ (GL (Fin n) ℂ) V) : Prop :=
  ∀ (v : V) (f : Module.Dual ℂ V), ∃ p q : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ g : GL (Fin n) ℂ, MvPolynomial.eval (glEntries g) q ≠ 0 ∧
      f (ρ g v) * MvPolynomial.eval (glEntries g) q = MvPolynomial.eval (glEntries g) p

/-- The scalar matrix `αI ∈ GL(n, ℂ)` of `α ∈ ℂ*`. -/
def scalarGL (α : ℂˣ) : GL (Fin n) ℂ :=
  Units.map (Matrix.scalar (Fin n) : ℂ →+* Matrix (Fin n) (Fin n) ℂ).toMonoidHom α

/-- A representation `φ` of `GL(n, ℂ)` is homogeneous of degree `m ∈ ℤ` (p. 440):
`φ(αA) = α^m φ(A)` for all `α ∈ ℂ*` and `A ∈ GL(n, ℂ)`. -/
def IsHomogeneousRep (ρ : Representation ℂ (GL (Fin n) ℂ) V) (m : ℤ) : Prop :=
  ∀ (α : ℂˣ) (g : GL (Fin n) ℂ), ρ (scalarGL α * g) = ((α ^ m : ℂˣ) : ℂ) • ρ g

/-- A representation `φ` on `V` is completely reducible (p. 442): every subrepresentation `U` of
`V` has a complementary subrepresentation `U'`, `V = U ⊕ U'`. This is Mathlib's
`Representation.IsSemisimpleRepresentation ρ` (`ComplementedLattice (Subrepresentation ρ)`),
written out. -/
def IsCompletelyReducible {G : Type*} [Monoid G] (ρ : Representation ℂ G V) : Prop :=
  ∀ U : Subrepresentation ρ, ∃ U' : Subrepresentation ρ, IsCompl U U'

/-! ## Laurent polynomials: evaluation, symmetry, homogeneity -/

/-- The monoid homomorphism `x^a ↦ θ^a` from the Laurent monomials to `ℂ`, at `θ ∈ (ℂ*)^n`. -/
def monoEvalHom (θ : Fin n → ℂˣ) : Multiplicative (Fin n →₀ ℤ) →* ℂ where
  toFun a := monoEval θ (Multiplicative.toAdd a)
  map_one' := by simp [monoEval]
  map_mul' a b := by
    simp [monoEval, zpow_add, Finset.prod_mul_distrib]

/-- Evaluation of a Laurent polynomial at `θ ∈ (ℂ*)^n`: the algebra homomorphism
`ℂ[x_1^{±1}, …, x_n^{±1}] → ℂ` sending `x^a` to `θ^a = θ_1^{a_1} ⋯ θ_n^{a_n}`. Evaluation at
`1^n` is `laurentEval (fun _ => 1)`. -/
def laurentEval (θ : Fin n → ℂˣ) : LaurentMv n →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin n →₀ ℤ) (monoEvalHom θ)

/-- A Laurent polynomial in `x_1, …, x_n` is symmetric: invariant under every permutation `σ` of
the variables, `x^a ↦ x^{a ∘ σ⁻¹}`. -/
def IsSymmetricLaurent (χ : LaurentMv n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), AddMonoidAlgebra.domCongr ℂ ℂ (Finsupp.domCongr σ) χ = χ

/-- A Laurent polynomial is homogeneous of degree `m ∈ ℤ`: every monomial `x^a` occurring in it
has total degree `a_1 + ⋯ + a_n = m`. -/
def IsHomogeneousLaurent (χ : LaurentMv n) (m : ℤ) : Prop :=
  ∀ a : Fin n →₀ ℤ, AddMonoidAlgebra.coeff χ a ≠ 0 → ∑ i, a i = m

/-! ## Multiplicities -/

/-- The multiplicity of a representation `σ` (in the book, an irreducible one) in a
representation `φ` of the same group (p. 443): the dimension of the space `Hom_G(σ, φ)` of
intertwining maps from `σ` to `φ`. -/
def multiplicity {G W : Type*} [Monoid G] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) (ρ : Representation ℂ G V) : ℕ :=
  Module.finrank ℂ (σ.IntertwiningMap ρ)

/-! ## Representations of `SL(n, ℂ)` -/

/-- The restriction of a representation of `GL(n, ℂ)` to `SL(n, ℂ)` (p. 445). -/
def restrictSL (ρ : Representation ℂ (GL (Fin n) ℂ) V) :
    Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V :=
  ρ.comp Matrix.SpecialLinearGroup.toGL

/-- The entries of `g ∈ SL(n, ℂ)`, as the point of `ℂ^{n × n}` at which polynomials in the matrix
entries are evaluated. -/
def slEntries (g : Matrix.SpecialLinearGroup (Fin n) ℂ) : Fin n × Fin n → ℂ :=
  fun ij => (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2

/-- A representation `σ` of `SL(n, ℂ)` on `V` is polynomial (p. 445): every matrix coefficient
`A ↦ f(σ(A) v)` (`v ∈ V`, `f ∈ V*`) is a polynomial in the entries of `A`. -/
def IsPolynomialRepSL (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V) : Prop :=
  ∀ (v : V) (f : Module.Dual ℂ V), ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ, f (σ g v) = MvPolynomial.eval (slEntries g) p

/-- A representation `σ` of `SL(n, ℂ)` on `V` is rational (p. 445): every matrix coefficient
`A ↦ f(σ(A) v)` is a rational function `p/q` of the entries of `A`, with `q` nonvanishing on all
of `SL(n, ℂ)`. -/
def IsRationalRepSL (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V) : Prop :=
  ∀ (v : V) (f : Module.Dual ℂ V), ∃ p q : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ, MvPolynomial.eval (slEntries g) q ≠ 0 ∧
      f (σ g v) * MvPolynomial.eval (slEntries g) q = MvPolynomial.eval (slEntries g) p

/-- The symmetric polynomial `e_n - 1 = x_1 ⋯ x_n - 1` of `Λ_n` (p. 445), as an element of the
subalgebra of symmetric polynomials in `x_1, …, x_n`. -/
def esymmSubOne (n : ℕ) : MvPolynomial.symmetricSubalgebra (Fin n) ℂ :=
  ⟨MvPolynomial.esymm (Fin n) ℂ n - 1,
    Subalgebra.sub_mem _ ((MvPolynomial.mem_symmetricSubalgebra _).2
      (MvPolynomial.esymm_isSymmetric (Fin n) ℂ n)) (Subalgebra.one_mem _)⟩

/-- The ring `Ξ_n = Λ_n / (e_n - 1)` (p. 445), `Λ_n` the ring of symmetric polynomials in
`x_1, …, x_n` over `ℂ`: the ring in which the characters of the polynomial representations of
`SL(n, ℂ)` take values. -/
abbrev XiRing (n : ℕ) : Type :=
  MvPolynomial.symmetricSubalgebra (Fin n) ℂ ⧸ Ideal.span {esymmSubOne n}

open Classical in
/-- The class in `Ξ_n` of the Schur polynomial `s_λ(x_1, …, x_n)` (p. 445). When `ℓ(λ) > n`,
`s_λ(x_1, …, x_n) = 0` (no semistandard tableau of shape `λ` has entries in `1, …, n`), and so is
its class. -/
def xiSchur (lam : YoungDiagram) : XiRing n :=
  if h : lam.colLen 0 ≤ n ∧ schurPoly ℂ n lam ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℂ then
    Ideal.Quotient.mk _ ⟨schurPoly ℂ n lam, h.2⟩
  else 0

/-- `ξ ∈ Ξ_n` is the character of a representation `σ` of `SL(n, ℂ)` (p. 445): `ξ` is the class of
a symmetric polynomial `f` with `tr σ(A) = f(θ_1, …, θ_n)` whenever `θ_1, …, θ_n` are the
eigenvalues of `A ∈ SL(n, ℂ)`. (The class does not depend on the choice of `f`, since
`θ_1 ⋯ θ_n = det A = 1`.) -/
def IsCharacterSL (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (ξ : XiRing n) : Prop :=
  ∃ f : MvPolynomial.symmetricSubalgebra (Fin n) ℂ, Ideal.Quotient.mk _ f = ξ ∧
    ∀ (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (θ : Fin n → ℂˣ),
      AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ →
        LinearMap.trace ℂ V (σ g) = MvPolynomial.eval (fun i => (θ i : ℂ)) (f : MvPolynomial _ ℂ)

end

end GLRepresentation

section SymmetricFunctionPlethysm

/-- The series `f(x_1^n, x_2^n, …)` (p. 447): the coefficient of `x^d` is the coefficient of
`x^{d/n}` in `f` when `n` divides every exponent `d i`, and `0` otherwise. -/
noncomputable def expandPow (n : ℕ) (f : MvPowerSeries ℕ ℚ) : MvPowerSeries ℕ ℚ :=
  fun d => by
    classical exact
      if ∀ i, n ∣ d i then MvPowerSeries.coeff (Finsupp.mapRange (· / n) (Nat.zero_div n) d) f
      else 0

/-- `p_λ[f] = ∏_{i=1}^{ℓ(λ)} f(x_1^{λ_i}, x_2^{λ_i}, …)` (p. 447). -/
noncomputable def psumPartPlethysm {n : ℕ} (lam : n.Partition) (f : MvPowerSeries ℕ ℚ) :
    MvPowerSeries ℕ ℚ :=
  (lam.parts.map fun k => expandPow k f).prod

/-- The degree-`k` part of the plethysm `g[f]`: `∑_{λ ⊢ k} c_λ p_λ[f]`, where `c_λ` are the
coordinates of the degree-`k` part of `g` in the power-sum basis `p_λ`. -/
noncomputable def plethysmDeg (k : ℕ) (g f : MvPowerSeries ℕ ℚ) : MvPowerSeries ℕ ℚ :=
  ∑ lam : k.Partition, basisCoord ℚ (psumPartFun ℚ) g lam • psumPartPlethysm lam f

/-- The plethysm `g[f]` (Definition A2.6 and its extension, p. 447; also written `f ∘ g`): for
`g = ∑_λ c_λ p_λ`, `g[f] = ∑_λ c_λ ∏_{i=1}^{ℓ(λ)} f(x_1^{λ_i}, x_2^{λ_i}, …)`, `c_λ` the
coordinates of the degree-`|λ|` part of `g` in the power-sum basis; the coefficient of `x^d` is
the sum over the degrees `k` of its coefficient in the degree-`k` part (a junk value when that
sum is infinite, for `g ∉ Λ`). For `f = ∑_i x^{a^i}` it is `g(x^{a^1}, x^{a^2}, …)`. -/
noncomputable def plethysm (g f : MvPowerSeries ℕ ℚ) : MvPowerSeries ℕ ℚ :=
  fun d => ∑ᶠ k : ℕ, MvPowerSeries.coeff d (plethysmDeg k g f)

/-- The ℕ-linear combinations of Schur functions `s_λ` (Theorem A2.7, p. 448). -/
def schurNatSpan : AddSubmonoid (MvPowerSeries ℕ ℚ) :=
  AddSubmonoid.closure (Set.range (schurFun ℚ))

end SymmetricFunctionPlethysm

section SymmetricGroupCharacterWreath

open scoped TensorProduct

/-- The wreath product `𝔖_k § 𝔖_m`: the pairs `(f, v)` with `f : [m] → 𝔖_k` and `v ∈ 𝔖_m`,
with product `(f, v) (g, w) = (i ↦ f(i) g(v⁻¹ i), v w)`. -/
abbrev Wreath (k m : ℕ) : Type :=
  (Fin m → Equiv.Perm (Fin k)) ⋊[mulAutArrow] Equiv.Perm (Fin m)

instance (k m : ℕ) : Fintype (Wreath k m) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- The permutation `(a, b) ↦ (v a, f(v a) b)` of `[m] × [k]` given by `(f, v)`. -/
def wreathProdPerm {k m : ℕ} (x : Wreath k m) : Equiv.Perm (Fin m × Fin k) where
  toFun p := (x.right p.1, x.left (x.right p.1) p.2)
  invFun p := (x.right⁻¹ p.1, (x.left p.1)⁻¹ p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The action of `𝔖_k § 𝔖_m` on `[m] × [k]`, `(f, v)·(a, b) = (v a, f(v a) b)`. -/
def wreathProdHom (k m : ℕ) : Wreath k m →* Equiv.Perm (Fin m × Fin k) where
  toFun := wreathProdPerm
  map_one' := by ext p <;> simp [wreathProdPerm]
  map_mul' x y := by
    have h (i : Fin m) : (x * y).left i = x.left i * y.left (x.right⁻¹ i) := rfl
    ext p <;> simp [wreathProdPerm, h, Equiv.Perm.mul_apply, -SemidirectProduct.mul_left]

/-- The equivalence `[m] × [k] ≃ [k m]` sending `(i, b)` to `k i + b`. -/
def wreathBlockEquiv (k m : ℕ) : Fin m × Fin k ≃ Fin (k * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m k))

/-- The embedding of `𝔖_k § 𝔖_m` into `𝔖_{km}`: `(f, v)` sends `k i + b` to `k (v i) + f(v i) b`,
so it permutes the blocks `{k i, …, k i + k - 1}` (`0`-indexed). -/
def wreathToPerm (k m : ℕ) : Wreath k m →* Equiv.Perm (Fin (k * m)) :=
  (Equiv.permCongrHom (wreathBlockEquiv k m)).toMonoidHom.comp (wreathProdHom k m)

/-- The composition `(k, k, …, k)` of `k m` with `m` parts. -/
def blockComposition (k m : ℕ) (hk : 0 < k) : Composition (k * m) where
  blocks := List.replicate m k
  blocks_pos h := (List.eq_of_mem_replicate h).symm ▸ hk
  blocks_sum := by simp [Nat.mul_comm]

variable {k m : ℕ}

/-- The representation `σ § ρ` of `𝔖_k § 𝔖_m` on `V^{⊗m} ⊗ W`:
`(f, v)·(x_1 ⊗ ⋯ ⊗ x_m ⊗ y) = (f(1)x_{v⁻¹(1)}) ⊗ ⋯ ⊗ (f(m)x_{v⁻¹(m)}) ⊗ (v·y)`. -/
noncomputable def wreathRep (σ : FDRep ℂ (Equiv.Perm (Fin k)))
    (ρ : FDRep ℂ (Equiv.Perm (Fin m))) :
    Representation ℂ (Wreath k m) ((⨂[ℂ] _ : Fin m, σ.V) ⊗[ℂ] ρ.V) where
  toFun x := TensorProduct.map
    ((PiTensorProduct.map fun i => σ.ρ (x.left i)) ∘ₗ
      (PiTensorProduct.reindex ℂ (fun _ : Fin m => σ.V) x.right).toLinearMap)
    (ρ.ρ x.right)
  map_one' := by
    refine TensorProduct.ext' fun t y => ?_
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      simp
      rfl
    | add a b ha hb => simp_all [TensorProduct.add_tmul]
  map_mul' x y := by
    have h (i : Fin m) : (x * y).left i = x.left i * y.left (x.right⁻¹ i) := rfl
    refine TensorProduct.ext' fun t z => ?_
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r x' =>
      simp [h, Module.End.mul_apply, -SemidirectProduct.mul_left]
      rfl
    | add a b ha hb => simp_all [TensorProduct.add_tmul]

/-- The character `χ^σ § χ^ρ` of `σ § ρ`. -/
noncomputable def wreathChar (σ : FDRep ℂ (Equiv.Perm (Fin k)))
    (ρ : FDRep ℂ (Equiv.Perm (Fin m))) (x : Wreath k m) : ℂ :=
  LinearMap.trace ℂ _ (wreathRep σ ρ x)

end SymmetricGroupCharacterWreath

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

section

open PowerSeries Finset Filter Topology PowerSeries.WithPiTopology

/-- Proposition 1.1.8: the series `∑ F j` converges (its partial sums converge) iff
`deg F j → ∞`. -/
theorem exists_tendsto_partialSum_iff {R : Type*} [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] (F : ℕ → PowerSeries R) :
    (∃ G, Tendsto (fun i => ∑ j ∈ range (i + 1), F j) atTop (𝓝 G)) ↔
      Tendsto (fun j => (F j).order) atTop (𝓝 ⊤) :=
  sorry

/-- Proposition 1.1.9: for `G j` with zero constant term, the product `∏ (1 + G j)` converges
(its partial products converge) iff `deg G j → ∞`. -/
theorem exists_tendsto_partialProd_one_add_iff {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] (G : ℕ → PowerSeries R) (hG : ∀ j, constantCoeff (G j) = 0) :
    (∃ P, Tendsto (fun i => ∏ j ∈ range (i + 1), (1 + G j)) atTop (𝓝 P)) ↔
      Tendsto (fun j => (G j).order) atTop (𝓝 ⊤) :=
  sorry

end

section

open Finset

/-- Proposition 1.2.1: the lattice paths (of any length) in `ℤ ^ d` from the origin to
`(a₁, …, a_d)` with steps the unit vectors `e₁, …, e_d` are counted by the multinomial
coefficient `(a₁ + ⋯ + a_d; a₁, …, a_d)`. -/
theorem ncard_latticePaths {d : ℕ} (a : Fin d → ℕ) :
    {p : Σ k : ℕ, Fin (k + 1) → Fin d → ℤ |
        IsLatticePath (Set.range fun i => Pi.single i 1) p.2 ∧ p.2 0 = 0 ∧
          p.2 (Fin.last p.1) = fun i => (a i : ℤ)}.ncard = Nat.multinomial univ a :=
  sorry

end

section

open Finset
variable {n : ℕ}

/-- **Proposition 1.3.1(a)**: the fundamental bijection. The map `w ↦ ŵ` is a bijection from
`S_n` to itself. -/
theorem exists_equiv_coe_eq_fundamentalWord :
    ∃ e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n), ∀ w, ⇑(e w) = fundamentalWord w :=
  sorry

/-- **Proposition 1.3.1(b)**: the number of cycles of `w` is the number of left-to-right maxima
of `ŵ`. -/
theorem numCycles_eq_card_ltrMaxima_fundamentalWord (w : Equiv.Perm (Fin n)) :
    numCycles w = (ltrMaxima (fundamentalWord w)).card :=
  sorry

/-- **Proposition 1.3.2**: if `#S = n` and `∑ i * c_i = n`, the number of permutations of `S` of
type `(c_1, …, c_n)` is `n! / (1^{c_1} c_1! 2^{c_2} c_2! ⋯ n^{c_n} c_n!)`. -/
theorem card_cycleTypeCount_eq {β : Type*} [Fintype β] [DecidableEq β]
    (hn : Fintype.card β = n) (c : ℕ → ℕ) (hc : ∑ i ∈ Icc 1 n, i * c i = n) :
    ((univ.filter fun w : Equiv.Perm β =>
        ∀ i ∈ (Icc 1 n : Finset ℕ), cycleTypeCount w i = c i).card : ℚ) =
      (n.factorial : ℚ) / ∏ i ∈ Icc 1 n, ((i : ℚ) ^ c i * ((c i).factorial : ℚ)) :=
  sorry

/-- **Theorem 1.3.3**: `∑_{n ≥ 0} Z_n x^n = exp(t_1 x + t_2 x^2 / 2 + t_3 x^3 / 3 + ⋯)`. The
inner series has coefficient `t_i / i` at `x^i` (and `0` at `x^0`, as `(0 : ℚ)⁻¹ = 0`). -/
theorem powerSeries_mk_cycleIndicator :
    PowerSeries.mk cycleIndicator =
      PowerSeries.subst
        (PowerSeries.mk fun i : ℕ => (i : ℚ)⁻¹ • (MvPolynomial.X i : MvPolynomial ℕ ℚ))
        (PowerSeries.exp (MvPolynomial ℕ ℚ)) :=
  sorry

end

section

open Finset Polynomial

/-- **Lemma 1.3.6**: `c(n, k) = (n - 1) c(n - 1, k) + c(n - 1, k - 1)` for `n, k ≥ 1`, written
for `n + 1` and `k + 1`, with `c` defined by counting permutations by their number of cycles. -/
theorem card_numCycles_succ_succ (n k : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin (n + 1)) => numCycles w = k + 1).card =
      n * (univ.filter fun w : Equiv.Perm (Fin n) => numCycles w = k + 1).card +
        (univ.filter fun w : Equiv.Perm (Fin n) => numCycles w = k).card :=
  sorry

/-- **Proposition 1.3.7**: `∑_{k=0}^n c(n, k) t^k = t (t + 1) (t + 2) ⋯ (t + n - 1)`. -/
theorem sum_stirlingFirst_mul_X_pow_eq_ascPochhammer (n : ℕ) :
    ∑ k ∈ range (n + 1), C (Nat.stirlingFirst n k) * X ^ k = ascPochhammer ℕ n :=
  sorry

/-- **Proposition 1.3.10**: the number of integer sequences `(a_1, …, a_n)` with
`0 ≤ a_i ≤ n - i` and exactly `k` values `a_i` equal to `0` is `c(n, k)`. Positions are
`0`-indexed, so the bound on `a i` is `n - 1 - i`, i.e. `a i ∈ range (n - i)`. -/
theorem card_filter_card_eq_zero_eq_stirlingFirst (n k : ℕ) :
    ((Fintype.piFinset fun i : Fin n => range (n - (i : ℕ))).filter fun a =>
        (univ.filter fun i => a i = 0).card = k).card = Nat.stirlingFirst n k :=
  sorry

/-- **Corollary 1.3.11**: the number of permutations of `[n]` with exactly `k` left-to-right
maxima is `c(n, k)`. -/
theorem card_ltrMaxima_eq_stirlingFirst (n k : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => (ltrMaxima ⇑w).card = k).card =
      Nat.stirlingFirst n k :=
  sorry

end

section

open Finset Polynomial
variable {n : ℕ}

/-- Proposition 1.3.12: the map `I : S_n → T_n` sending a permutation to its inversion table is
a bijection. -/
theorem bijOn_inversionTable (n : ℕ) :
    Set.BijOn (inversionTable (n := n)) Set.univ (inversionTables n : Set (Fin n → ℕ)) :=
  sorry

/-- Corollary 1.3.13: `∑_{w ∈ S_n} q ^ inv(w) = (1 + q)(1 + q + q²)⋯(1 + q + ⋯ + q ^ (n - 1))`. -/
theorem sum_X_pow_numInversions (R : Type*) [CommSemiring R] (n : ℕ) :
    ∑ w : Equiv.Perm (Fin n), (X : R[X]) ^ numInversions ⇑w = qFactorial R n :=
  sorry

/-- Proposition 1.3.14: `inv(w) = inv(w⁻¹)`. -/
theorem numInversions_inv (w : Equiv.Perm (Fin n)) : numInversions ⇑w⁻¹ = numInversions ⇑w :=
  sorry

end

section

open Finset

/-- Proposition 1.4.1, equation (1.35): if `S = {s₁ < ⋯ < s_k} ⊆ [n - 1]`, then
`α_n(S)` is the multinomial coefficient `(n; s₁, s₂ - s₁, …, s_k - s_{k-1}, n - s_k)`. The parts
are indexed by `S ∪ {n} = {s₁, …, s_k, n}`: the part of `s` is `s` minus the largest element of
`S ∪ {0}` below `s`, i.e. `s_i - s_{i-1}` with `s₀ = 0`, and `n - s_k` for `s = n`. -/
theorem alphaDes_eq_multinomial (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 (n - 1)) :
    alphaDes n S =
      Nat.multinomial (insert n S) fun s => s - ((insert 0 S).filter (· < s)).sup id :=
  sorry

end

section

open Finset
variable {n : ℕ}

/-- **Proposition 1.4.3**, excedances: for `d ≥ 1`, the number of permutations of `[d]` with `k`
excedances is the Eulerian number `A(d, k + 1)`. (For `d = 0` the book's convention
`A(0, k) = δ_{0k}` makes the statement false at `k = 0`.) -/
theorem card_excedances_eq_eulerian (d k : ℕ) (hd : 1 ≤ d) :
    (univ.filter fun w : Equiv.Perm (Fin d) => (excedances w).card = k).card =
      eulerian d (k + 1) :=
  sorry

/-- **Proposition 1.4.3**, weak excedances: the number of permutations of `[d]` with `k + 1`
weak excedances is the Eulerian number `A(d, k + 1)`. -/
theorem card_weakExcedances_eq_eulerian (d k : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin d) => (weakExcedances w).card = k + 1).card =
      eulerian d (k + 1) :=
  sorry

/-- **Proposition 1.4.4**, equation (1.37): `∑_{m ≥ 0} m ^ d x ^ m = A_d(x) / (1 - x) ^ (d + 1)`
for every `d ≥ 0` (with `0 ^ 0 = 1`), stated with the denominator cleared: `(1 - x) ^ (d + 1)` is
a unit of `ℤ⟦x⟧`, so this determines the series. -/
theorem mk_pow_mul_one_sub_X_pow (d : ℕ) :
    PowerSeries.mk (fun m : ℕ => (m : ℤ) ^ d) * (1 - PowerSeries.X) ^ (d + 1) =
      (((eulerianPoly d).map (Nat.castRingHom ℤ) : Polynomial ℤ) : PowerSeries ℤ) :=
  sorry

/-- **Proposition 1.4.5**, equation (1.40):
`∑_{d ≥ 0} A_d(x) t ^ d / d! = (1 - x) / (1 - x e ^ {(1 - x) t})`, as power series in `t` over
`ℚ[x]`, stated with the denominator cleared. The denominator `1 - x e ^ {(1 - x) t}` has constant
term `1 - x ≠ 0`, so it is a nonzero element of the integral domain `ℚ[x]⟦t⟧` and the identity
determines the left-hand side. -/
theorem egf_eulerianPoly_mul :
    egf (fun d => (eulerianPoly d).map (Nat.castRingHom ℚ)) *
        (1 - PowerSeries.C Polynomial.X *
          PowerSeries.rescale (1 - Polynomial.X) (PowerSeries.exp (Polynomial ℚ))) =
      PowerSeries.C (1 - Polynomial.X) :=
  sorry

end

section

open Finset Polynomial
open scoped List
variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Proposition 1.4.6: `∑_{w ∈ 𝔖_n} q ^ maj(w) = (n)!`. -/
theorem sum_X_pow_maj (R : Type*) [CommSemiring R] (n : ℕ) :
    ∑ w : Equiv.Perm (Fin n), (X : R[X]) ^ maj ⇑w = qFactorial R n :=
  sorry

/-- Theorem 1.4.8: the Foata map preserves the inverse descent set, `ID(ϕ(w)) = ID(w)`. -/
theorem invDescentSet_foata (w v : Equiv.Perm (Fin n)) (hv : ⇑v = foataWord ⇑w) :
    invDescentSet v = invDescentSet w :=
  sorry

/-- Corollary 1.4.9, first pair: `(inv, maj)` have a symmetric joint distribution on `𝔖_n`. -/
theorem hasSymmJointDistrib_numInversions_maj (n : ℕ) :
    HasSymmJointDistrib (fun w : Equiv.Perm (Fin n) => numInversions ⇑w)
      (fun w => maj ⇑w) :=
  sorry

/-- Corollary 1.4.9, second pair: `(inv, imaj)` have a symmetric joint distribution on `𝔖_n`. -/
theorem hasSymmJointDistrib_numInversions_imaj (n : ℕ) :
    HasSymmJointDistrib (fun w : Equiv.Perm (Fin n) => numInversions ⇑w) imaj :=
  sorry

/-- Corollary 1.4.9, third pair: `(maj, imaj)` have a symmetric joint distribution on `𝔖_n`. -/
theorem hasSymmJointDistrib_maj_imaj (n : ℕ) :
    HasSymmJointDistrib (fun w : Equiv.Perm (Fin n) => maj ⇑w) imaj :=
  sorry

end

section

open Finset
variable {n : ℕ}

/-- **Definition 1.4.10**: `f : [n] → β` is `w`-compatible exactly when
`f(w_1) ≥ f(w_2) ≥ ⋯ ≥ f(w_n)` and `f(w_i) > f(w_{i+1})` whenever `w_i > w_{i+1}`. -/
theorem isCompatible_iff {β : Type*} [LinearOrder β] (w : Equiv.Perm (Fin n)) (f : Fin n → β) :
    IsCompatible w f ↔ (∀ i j : Fin n, j.val = i.val + 1 → f (w j) ≤ f (w i)) ∧
      ∀ i j : Fin n, j.val = i.val + 1 → w j < w i → f (w j) < f (w i) :=
  sorry

/-- Lemma 1.4.11: every `f : [n] → β`, into a linear order, is `w`-compatible for exactly one
permutation `w`. -/
theorem existsUnique_isCompatible {β : Type*} [LinearOrder β] (f : Fin n → β) :
    ∃! w : Equiv.Perm (Fin n), IsCompatible w f :=
  sorry

/-- Equation (1.45): `#A_m(w) = ((m - des(w), d))`, which is `0` when `m < des(w)` and `d ≥ 1`
(truncated subtraction gives `((0, d)) = 0`). -/
theorem card_compatibleSetBounded {d : ℕ} (m : ℕ) (w : Equiv.Perm (Fin d)) :
    #(compatibleSetBounded m w) = Nat.multichoose (m - des ⇑w) d :=
  sorry

/-- Equation (1.46): `∑_{m ≥ 1} #A_m(w) x ^ m = x ^ (1 + des(w)) / (1 - x) ^ (d + 1)`, with the
denominator multiplied out. -/
theorem powerSeries_card_compatibleSetBounded {d : ℕ} (w : Equiv.Perm (Fin d)) :
    PowerSeries.mk (fun m => if m = 0 then 0 else (#(compatibleSetBounded m w) : ℤ)) *
        (1 - PowerSeries.X) ^ (d + 1) =
      PowerSeries.X ^ (1 + des ⇑w) :=
  sorry

/-- Equation (1.47): `∑_{f ∈ A(w)} q ^ |f| = q ^ maj(w) / ((1 - q)(1 - q²)⋯(1 - qⁿ))`, with the
denominator multiplied out; the coefficient of `q ^ k` counts the `f ∈ A(w)` with `|f| = k`. -/
theorem powerSeries_ncard_compatibleSet (w : Equiv.Perm (Fin n)) :
    PowerSeries.mk (fun k => ((compatibleSet w ∩ {f | ∑ i, f i = k}).ncard : ℤ)) *
        ∏ i ∈ range n, (1 - PowerSeries.X ^ (i + 1)) =
      PowerSeries.X ^ maj ⇑w :=
  sorry

end

section

open Finset
variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Proposition 1.5.1: `∑_{w ∈ S₁₃₂(n)} q ^ inv(w) = ∑_λ q ^ |λ|`, the sum over the sequences
`λ₁ ≥ ⋯ ≥ λₙ ≥ 0` with `λᵢ ≤ n - i`. -/
theorem sum_avoids_132_X_pow_numInversions (n : ℕ) :
    ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Avoids ⇑w (Equiv.swap (1 : Fin 3) 2)),
        (Polynomial.X : Polynomial ℕ) ^ numInversions ⇑w =
      ∑ l ∈ staircaseSeqs n, Polynomial.X ^ ∑ i, l i :=
  sorry

end

section

open Finset
variable {n : ℕ}

/-- Proposition 1.5.3(a): there are `n!` increasing binary trees on `[n]`. -/
theorem ncard_increasingBinaryTree (n : ℕ) :
    {t | IsIncreasingBinaryTree n t}.ncard = n.factorial :=
  sorry

/-- Proposition 1.5.3(b): the increasing binary trees on `[n]` with exactly `k` vertices having a
left successor are counted by the Eulerian number `A(n, k + 1)`. -/
theorem ncard_increasingBinaryTree_numWithLeft {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    {t | IsIncreasingBinaryTree n t ∧ numWithLeft t = k}.ncard = eulerian n (k + 1) :=
  sorry

/-- Proposition 1.5.3(c): the complete increasing binary trees on `[2n + 1]` are counted by the
Euler number `E_{2n+1}`. -/
theorem ncard_complete_increasingBinaryTree (n : ℕ) :
    {t | IsIncreasingBinaryTree (2 * n + 1) t ∧ IsComplete t}.ncard = eulerNumber (2 * n + 1) :=
  sorry

/-- Proposition 1.5.5(a): there are `n!` unordered increasing trees on `{0, …, n}`. -/
theorem card_increasingTrees (n : ℕ) : (increasingTrees n).card = n.factorial :=
  sorry

/-- Proposition 1.5.5(b): the increasing trees on `{0, …, n}` whose root has exactly `k`
successors are counted by the signless Stirling number `c(n, k)`. -/
theorem card_increasingTrees_root (n k : ℕ) :
    ((increasingTrees n).filter fun p => (univ.filter fun i => p i = 0).card = k).card =
      Nat.stirlingFirst n k :=
  sorry

/-- Proposition 1.5.5(c): the increasing trees on `{0, …, n}` with exactly `k` endpoints are
counted by the Eulerian number `A(n, k)`. -/
theorem card_increasingTrees_endpoints (n k : ℕ) :
    ((increasingTrees n).filter fun p =>
        (univ.filter fun i : Fin n => ∀ j, p j ≠ i.val + 1).card = k).card = eulerian n k :=
  sorry

end

section

open Finset PowerSeries

/-- Proposition 1.6.1: `∑_{n ≥ 0} E_n xⁿ / n! = sec x + tan x`. -/
theorem egf_eulerNumber : egf (fun n => (eulerNumber n : ℚ)) = secSeries + tanSeries :=
  sorry

end

section

open Finset

/-- Proposition 1.6.2: the flip-equivalence classes of increasing binary trees on `[n]` are counted
by the Euler number `E_n`. -/
theorem natCard_flipClasses_eq_eulerNumber {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (FlipClasses n) = eulerNumber n :=
  sorry

end

section

open Finset
variable {n : ℕ}

/-- Theorem 1.6.3, first part: the `ab`-index is `Φ_n(a + b, ab + ba)` for exactly one
noncommutative polynomial `Φ_n` in `c` and `d`, the `cd`-index. -/
theorem existsUnique_cdSubst_eq_abIndex (n : ℕ) : ∃! Φ, cdSubst Φ = abIndex n :=
  sorry

/-- Theorem 1.6.3, second part: the `cd`-index is a sum of `E_n` monomials in `c` and `d`. -/
theorem exists_cdIndex_eq_sum_monomials (n : ℕ) {Φ : FreeAlgebra ℤ CDLetter}
    (hΦ : cdSubst Φ = abIndex n) :
    ∃ ms : Multiset (List CDLetter), Multiset.card ms = eulerNumber n ∧
      Φ = (ms.map fun m => (m.map (FreeAlgebra.ι ℤ)).prod).sum :=
  sorry

/-- Proposition 1.6.4: if `ω(S) ⊊ ω(T)` then `β_n(S) < β_n(T)`. -/
theorem betaDes_lt_of_omega_ssubset {S T : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1))
    (hT : T ⊆ Icc 1 (n - 1)) (h : omega n S ⊂ omega n T) : betaDes n S < betaDes n T :=
  sorry

/-- Corollary 1.6.5, first part: `β_n(S) ≤ E_n`. -/
theorem betaDes_le_eulerNumber (n : ℕ) (S : Finset ℕ) : betaDes n S ≤ eulerNumber n :=
  sorry

end

section

open Finset Polynomial
variable (R : Type*) [CommSemiring R]

/-- **Proposition 1.7.1.** For the multiset `M = {1 ^ a_1, ..., m ^ a_m}` of cardinality
`n = a_1 + ⋯ + a_m`, `∑_{w ∈ S_M} q ^ inv(w) = (n; a_1, ..., a_m)`. -/
theorem sum_wordsOf_X_pow_numInversions {m : ℕ} (a : Fin m → ℕ) :
    ∑ w ∈ wordsOf a, (X : R[X]) ^ numInversions w = qMultinomial R a :=
  sorry

end

section

open Finset Polynomial

/-- **Proposition 1.7.2.** The number of `k`-dimensional subspaces of `F_q ^ n` is `(n k)`
evaluated at `q = #F_q`. -/
theorem card_finrank_eq_qBinom_eval (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    Nat.card {W : Submodule F (Fin n → F) // Module.finrank F W = k} =
      (qBinom ℕ n k).eval (Fintype.card F) :=
  sorry

end

section

open Finset Polynomial

/-- **Proposition 1.7.3.** `∑_n p(j, k, n) q ^ n = (j+k j)`: the coefficient of `q ^ n` in the
q-binomial coefficient `(j+k j)` is the number of partitions of `n` into at most `k` parts with
largest part at most `j`. -/
theorem coeff_qBinom_eq_numPartitionsBox (R : Type*) [Semiring R] (j k n : ℕ) :
    (qBinom R (j + k) j).coeff n = (numPartitionsBox j k n : R) :=
  sorry

end

section

open Finset
open PowerSeries PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

/-- **Proposition 1.8.1.** For sets `S_i ⊆ ℕ` (`i ≥ 1`), the generating function
`∑_λ q_1 ^ m_1(λ) q_2 ^ m_2(λ) ⋯` over all partitions `λ` (of all `n`) whose multiplicities satisfy
`m_i(λ) ∈ S_i` equals `∏_{i ≥ 1} ∑_{j ∈ S_i} q_i ^ j`. The variable `q_i` is `X i`; the monomial of
`λ` is `l.parts.toFinsupp`, the map `i ↦ m_i(λ)`. Each inner series and the product converge,
and the sum over partitions converges to the product. -/
theorem tsum_monomial_count_mem_eq_tprod (S : ℕ → Set ℕ) :
    (∀ i : ℕ, Summable fun j : S (i + 1) =>
        (MvPowerSeries.X (i + 1) : MvPowerSeries ℕ ℤ) ^ (j : ℕ)) ∧
      Multipliable (fun i : ℕ =>
        ∑' j : S (i + 1), (MvPowerSeries.X (i + 1) : MvPowerSeries ℕ ℤ) ^ (j : ℕ)) ∧
      HasSum (fun l : {l : Σ n, Nat.Partition n // ∀ i, 0 < i → l.2.parts.count i ∈ S i} =>
          MvPowerSeries.monomial l.1.2.parts.toFinsupp (1 : ℤ))
        (∏' i : ℕ, ∑' j : S (i + 1), (MvPowerSeries.X (i + 1) : MvPowerSeries ℕ ℤ) ^ (j : ℕ)) :=
  sorry

/-- **Corollary 1.8.2.** With `p(S, n)` the number of partitions of `n` whose multiplicities
satisfy `m_i(λ) ∈ S_i` for all `i ≥ 1`: `∑_n p(S, n) q ^ n = ∏_{i ≥ 1} ∑_{j ∈ S_i} q ^ (i j)`, each
inner series and the product converging. -/
theorem powerSeries_card_count_mem_eq_tprod (S : ℕ → Set ℕ) :
    (∀ i : ℕ, Summable fun j : S (i + 1) => (X : ℤ⟦X⟧) ^ ((i + 1) * (j : ℕ))) ∧
      HasProd (fun i : ℕ => ∑' j : S (i + 1), (X : ℤ⟦X⟧) ^ ((i + 1) * (j : ℕ)))
        (PowerSeries.mk fun n =>
          (Nat.card {l : Nat.Partition n // ∀ i, 0 < i → l.parts.count i ∈ S i} : ℤ)) :=
  sorry

/-- **Proposition 1.8.3.** `∑_{i ≥ 1} (i - 1) λ_i = ∑_{i ≥ 1} (λ'_i choose 2)`. Both sums are
finite: `λ_i = λ'_i = 0` for `i > n`. -/
theorem sum_mul_partitionPart_eq_sum_choose {n : ℕ} (l : Nat.Partition n) :
    ∑ i ∈ range n, i * partitionPart l i =
      ∑ i ∈ range n, (partitionPart (partitionConjugate l) i).choose 2 :=
  sorry

/-- **Proposition 1.8.4.** With `c(n)` the number of self-conjugate partitions of `n`:
`∑_n c(n) q ^ n = (1 + q)(1 + q ^ 3)(1 + q ^ 5) ⋯`, the product converging. -/
theorem powerSeries_card_selfConjugate_eq_tprod :
    HasProd (fun i : ℕ => 1 + (X : ℤ⟦X⟧) ^ (2 * i + 1))
      (PowerSeries.mk fun n =>
        (((univ : Finset (Nat.Partition n)).filter fun l =>
          partitionConjugate l = l).card : ℤ)) :=
  sorry

end

section

open Finset

/-- **Proposition 1.8.5.** The number of partitions of `n` into distinct parts equals the number of
partitions of `n` into odd parts. -/
theorem card_distinct_parts_eq_card_odd_parts (n : ℕ) :
    ((univ : Finset (Nat.Partition n)).filter fun l => l.parts.Nodup).card =
      ((univ : Finset (Nat.Partition n)).filter fun l => ∀ i ∈ l.parts, Odd i).card :=
  sorry

end

section

open Finset
open MvPowerSeries MvPowerSeries.WithPiTopology

/-- **Proposition 1.8.6(a)**, (1.82):
`1 / ∏_{i ≥ 1} (1 - x q ^ i) = ∑_{k ≥ 0} x ^ k q ^ k / ((1 - q) ⋯ (1 - q ^ k))`, the product
and the series converging. -/
theorem inv_tprod_one_sub_eq_tsum :
    Multipliable (fun i : ℕ => 1 - (X 0 : MvPowerSeries (Fin 2) ℚ) *
        (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (i + 1)) ∧
      HasSum (fun k : ℕ => (X 0 : MvPowerSeries (Fin 2) ℚ) ^ k *
          (X 1 : MvPowerSeries (Fin 2) ℚ) ^ k *
          (∏ i ∈ range k, (1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (i + 1)))⁻¹)
        (∏' i : ℕ, (1 - (X 0 : MvPowerSeries (Fin 2) ℚ) *
          (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (i + 1)))⁻¹ :=
  sorry

/-- **Proposition 1.8.6(b)**: `1 / ∏_{i ≥ 1} (1 - x q ^ i) =
∑_{k ≥ 0} x ^ k q ^ (k ^ 2) / ((1 - q) ⋯ (1 - q ^ k) (1 - x q) ⋯ (1 - x q ^ k))`, the product and
the series converging. -/
theorem inv_tprod_one_sub_eq_tsum_durfee :
    Multipliable (fun i : ℕ => 1 - (X 0 : MvPowerSeries (Fin 2) ℚ) *
        (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (i + 1)) ∧
      HasSum (fun k : ℕ => (X 0 : MvPowerSeries (Fin 2) ℚ) ^ k *
          (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (k ^ 2) *
          ((∏ i ∈ range k, (1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (i + 1))) *
            ∏ i ∈ range k, (1 - (X 0 : MvPowerSeries (Fin 2) ℚ) *
              (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (i + 1)))⁻¹)
        (∏' i : ℕ, (1 - (X 0 : MvPowerSeries (Fin 2) ℚ) *
          (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (i + 1)))⁻¹ :=
  sorry

end

section

open Finset
open MvPowerSeries MvPowerSeries.WithPiTopology

/-- **Proposition 1.8.6(c)**, (1.83):
`∏_{i ≥ 1} (1 + x q ^ i) = ∑_{k ≥ 0} x ^ k q ^ (k+1 choose 2) / ((1 - q) ⋯ (1 - q ^ k))`, the
product and the series converging. -/
theorem tprod_one_add_eq_tsum :
    Multipliable (fun i : ℕ => 1 + (X 0 : MvPowerSeries (Fin 2) ℚ) *
        (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (i + 1)) ∧
      HasSum (fun k : ℕ => (X 0 : MvPowerSeries (Fin 2) ℚ) ^ k *
          (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (k + 1).choose 2 *
          (∏ i ∈ range k, (1 - (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (i + 1)))⁻¹)
        (∏' i : ℕ, (1 + (X 0 : MvPowerSeries (Fin 2) ℚ) *
          (X 1 : MvPowerSeries (Fin 2) ℚ) ^ (i + 1))) :=
  sorry

end

section

open Finset PowerSeries PowerSeries.WithPiTopology

/-- **Proposition 1.8.7** (pentagonal number theorem), (1.88):
`∏_{k ≥ 1} (1 - x ^ k) = ∑_{n ∈ ℤ} (-1) ^ n x ^ (n (3n - 1) / 2)`, the product and the series
converging. -/
theorem tprod_one_sub_X_pow_eq_tsum_pentagonal :
    Multipliable (fun k : ℕ => 1 - (X : ℤ⟦X⟧) ^ (k + 1)) ∧
      HasSum (fun n : ℤ => (-1 : ℤ⟦X⟧) ^ n.natAbs * X ^ pentagonal n)
        (∏' k : ℕ, (1 - (X : ℤ⟦X⟧) ^ (k + 1))) :=
  sorry

end

section

open Finset Polynomial

/-- Proposition 1.9.1(a): `∑_k S(m, k) s(k, n) = δ_{mn}`. -/
theorem sum_stirlingSecond_mul_stirlingFirstSigned (m n : ℕ) :
    ∑ k ∈ range (m + 1), (Nat.stirlingSecond m k : ℤ) * stirlingFirstSigned k n =
      if m = n then 1 else 0 :=
  sorry

/-- Proposition 1.9.1(b), Stirling inversion: `b_n = ∑_k S(n, k) a_k` for all `n` if and only if
`a_n = ∑_k s(n, k) b_k` for all `n`. -/
theorem stirling_inversion {K : Type*} [CommRing K] (a b : ℕ → K) :
    (∀ n, b n = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : K) * a k) ↔
      ∀ n, a n = ∑ k ∈ range (n + 1), (stirlingFirstSigned n k : K) * b k :=
  sorry

end

section

open Finset Polynomial

/-- Proposition 1.9.2(a): over a field of characteristic `0`, `f : ℤ → K` is a polynomial of degree
at most `d` if and only if `Δ ^ (d + 1) f = 0`. -/
theorem exists_polynomial_iff_fwdDiff_iter_eq_zero {K : Type*} [Field K] [CharZero K]
    (f : ℤ → K) (d : ℕ) :
    (∃ P : K[X], P.degree ≤ d ∧ ∀ n : ℤ, f n = P.eval (n : K)) ↔ (fwdDiff 1)^[d + 1] f = 0 :=
  sorry

/-- Proposition 1.9.2(b): a polynomial function `f : ℤ → K` of degree at most `d` is
`f n = ∑_{k = 0}^{d} Δ ^ k f (0) (n choose k)`. -/
theorem eq_sum_fwdDiff_iter_mul_choose {K : Type*} [Field K] [CharZero K] (f : ℤ → K) (d : ℕ)
    (hf : ∃ P : K[X], P.degree ≤ d ∧ ∀ n : ℤ, f n = P.eval (n : K)) (n : ℤ) :
    f n = ∑ k ∈ range (d + 1), (fwdDiff 1)^[k] f 0 * (Ring.choose n k : K) :=
  sorry

/-- Proposition 1.9.2(c): `Δ ^ k 0 ^ d = k! S(d, k)`. -/
theorem fwdDiff_iter_pow_zero {R : Type*} [CommRing R] (k d : ℕ) :
    (fwdDiff 1)^[k] (fun n : ℤ => (n : R) ^ d) 0 =
      (k.factorial * Nat.stirlingSecond d k : ℕ) :=
  sorry

/-- Corollary 1.9.3: a polynomial function `f : ℤ → K` of degree at most `d` takes integer values
on `ℤ` if and only if `Δ ^ k f (0) ∈ ℤ` for `0 ≤ k ≤ d`. -/
theorem forall_int_iff_fwdDiff_iter_int {K : Type*} [Field K] [CharZero K] (f : ℤ → K) (d : ℕ)
    (hf : ∃ P : K[X], P.degree ≤ d ∧ ∀ n : ℤ, f n = P.eval (n : K)) :
    (∀ n : ℤ, ∃ m : ℤ, f n = m) ↔ ∀ k ≤ d, ∃ m : ℤ, (fwdDiff 1)^[k] f 0 = m :=
  sorry

end

section

open Finset Polynomial

/-- Entry 3 of the Twelvefold Way: the number of surjections `N → X` is `x! S(n, x)`. -/
theorem card_surjective {N X : Type*} [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X] :
    #{f : N → X | Function.Surjective f} =
      (Fintype.card X).factorial * Nat.stirlingSecond (Fintype.card N) (Fintype.card X) :=
  sorry

end

section

open Finset
variable {N X : Type*}
variable [Fintype N] [Fintype X]

/-- The Twelvefold Way, entry 4: there are `((x n))` functions `N → X` up to permutations of `N`. -/
theorem card_quot_ballsEquiv :
    Nat.card (Quot (BallsEquiv (N := N) (X := X))) =
      Nat.multichoose (Fintype.card X) (Fintype.card N) :=
  sorry

/-- The Twelvefold Way, entry 5: there are `(x choose n)` injective functions `N → X` up to
permutations of `N`. -/
theorem card_quot_ballsEquiv_injective :
    Nat.card {q : Quot (BallsEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Injective f} =
      (Fintype.card X).choose (Fintype.card N) :=
  sorry

/-- The Twelvefold Way, entry 6: there are `((x, n - x))` surjective functions `N → X` up to
permutations of `N` (and none when `n < x`). -/
theorem card_quot_ballsEquiv_surjective :
    Nat.card {q : Quot (BallsEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Surjective f} =
      if Fintype.card X ≤ Fintype.card N then
        Nat.multichoose (Fintype.card X) (Fintype.card N - Fintype.card X)
      else 0 :=
  sorry

/-- The Twelvefold Way, entry 7: there are `S(n, 0) + ⋯ + S(n, x)` functions `N → X` up to
permutations of `X`. -/
theorem card_quot_boxesEquiv :
    Nat.card (Quot (BoxesEquiv (N := N) (X := X))) =
      ∑ k ∈ range (Fintype.card X + 1), Nat.stirlingSecond (Fintype.card N) k :=
  sorry

/-- The Twelvefold Way, entry 8: there is one injective function `N → X` up to permutations of `X`
if `n ≤ x`, and none otherwise. -/
theorem card_quot_boxesEquiv_injective :
    Nat.card {q : Quot (BoxesEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Injective f} =
      if Fintype.card N ≤ Fintype.card X then 1 else 0 :=
  sorry

/-- The Twelvefold Way, entry 9: there are `S(n, x)` surjective functions `N → X` up to permutations
of `X`. -/
theorem card_quot_boxesEquiv_surjective :
    Nat.card {q : Quot (BoxesEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Surjective f} =
      Nat.stirlingSecond (Fintype.card N) (Fintype.card X) :=
  sorry

/-- The Twelvefold Way, entry 10: there are `p_0(n) + ⋯ + p_x(n)` functions `N → X` up to
permutations of `N` and of `X`. -/
theorem card_quot_bothEquiv :
    Nat.card (Quot (BothEquiv (N := N) (X := X))) =
      ∑ k ∈ range (Fintype.card X + 1), numPartitionsParts (Fintype.card N) k :=
  sorry

/-- The Twelvefold Way, entry 11: there is one injective function `N → X` up to permutations of `N`
and of `X` if `n ≤ x`, and none otherwise. -/
theorem card_quot_bothEquiv_injective :
    Nat.card {q : Quot (BothEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Injective f} =
      if Fintype.card N ≤ Fintype.card X then 1 else 0 :=
  sorry

/-- The Twelvefold Way, entry 12: there are `p_x(n)` surjective functions `N → X` up to permutations
of `N` and of `X`. -/
theorem card_quot_bothEquiv_surjective :
    Nat.card {q : Quot (BothEquiv (N := N) (X := X)) //
        ∀ f, Quot.mk _ f = q → Function.Surjective f} =
      numPartitionsParts (Fintype.card N) (Fintype.card X) :=
  sorry

end

section

open Finset
variable (F : Type*) [Field F] [Fintype F]

/-- Proposition 1.10.1, (1.100): `#GL(n, q) = q^{C(n,2)} (q-1)^n (n)!`. -/
theorem card_GL_eq (n : ℕ) :
    Nat.card (GL (Fin n) F) =
      Fintype.card F ^ n.choose 2 * (Fintype.card F - 1) ^ n *
        (qFactorial ℕ n).eval (Fintype.card F) :=
  sorry

end

section

open Finset Polynomial
variable (F : Type*) [Field F] [Fintype F]

/-- Proposition 1.10.2: `ω(n, q) = ∑_j p_j(n) q^j`. -/
theorem numConjClasses_eq_sum (n : ℕ) :
    numConjClasses F n = ∑ j ∈ range (n + 1), numPartitionsParts n j * Fintype.card F ^ j :=
  sorry

open PowerSeries.WithPiTopology in
/-- Proposition 1.10.2, generating function: `∑_n ω(n, q) x^n = ∏_{j ≥ 1} (1 - q x^j)^{-1}`. -/
theorem hasProd_numConjClasses :
    HasProd (fun j : ℕ =>
        (1 - PowerSeries.C (Fintype.card F : ℚ) * PowerSeries.X ^ (j + 1))⁻¹)
      (PowerSeries.mk fun n => (numConjClasses F n : ℚ)) :=
  sorry

end

section

open Finset Polynomial
variable (F : Type*) [Field F] [Fintype F]

open PowerSeries.WithPiTopology in
/-- Theorem 1.10.4, (1.105):
`∑_n Z_n(t; q) x^n = ∏_{f ∈ I} ∑_{λ ∈ Par} t_{f,λ} x^{|λ| deg f} / c_f(λ)`,
for every specialization `t_{f,λ} ↦ t(f, λ)` of the indeterminates into a commutative
`ℚ`-algebra (with any topology); the polynomial identity is the case `t = X`. -/
theorem hasProd_matrixCycleIndicator (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R]
    (t : MonicIrreducible F × Par → R) :
    HasProd (fun f : MonicIrreducible F => PowerSeries.mk fun m =>
        if (f : F[X]).natDegree ∣ m then
          ∑ l : (m / (f : F[X]).natDegree).Partition,
            (centralizerCount F f ⟨_, l⟩ : ℚ)⁻¹ • MvPolynomial.aeval t (cycleVar F f ⟨_, l⟩)
        else 0)
      (PowerSeries.mk fun n => MvPolynomial.aeval t (matrixCycleIndicator F n)) :=
  sorry

end

section

open Finset Polynomial
variable (F : Type*) [Field F]

/-- Lemma 1.10.5: `c_{z-a}(⟨1^k⟩) = γ(k)`. -/
theorem centralizerCount_X_sub_C_replicate [Finite F] (a : F) (k : ℕ) :
    centralizerCount F ⟨X - C a, monic_X_sub_C a, irreducible_X_sub_C a⟩
        ⟨_, Nat.Partition.ofMultiset (Multiset.replicate k 1)⟩ =
      Nat.card (GL (Fin k) F) :=
  sorry

end

section

open Finset Polynomial
variable (F : Type*) [Field F] [Fintype F]

/-- Corollary 1.10.6: with `d_n` the number of diagonalizable `M ∈ Mat(n, q)`,
`∑_n d_n x^n / γ(n) = (∑_k x^k / γ(k))^q`. -/
theorem diagonalizable_genFun :
    (PowerSeries.mk fun n => (Nat.card {M : Matrix (Fin n) (Fin n) F // IsDiagonalizable M} : ℚ) /
        Nat.card (GL (Fin n) F)) =
      (PowerSeries.mk fun k => (1 : ℚ) / Nat.card (GL (Fin k) F)) ^ Fintype.card F :=
  sorry

/-- Theorem 1.10.7, (1.108): `c_f(λ) = ∏_{i ≥ 1} ∏_{j=1}^{m_i} (q^{h_i d} - q^{(h_i - j) d})`,
where `d = deg f` and `m_i` is the number of parts of `λ` equal to `i`. -/
theorem centralizerCount_eq_prod (f : MonicIrreducible F) (l : Par) :
    centralizerCount F f l =
      ∏ i ∈ Icc 1 l.1, ∏ j ∈ Icc 1 (l.2.parts.count i),
        (Fintype.card F ^ (conjPartialSum l.2.parts i * (f : F[X]).natDegree) -
          Fintype.card F ^ ((conjPartialSum l.2.parts i - j) * (f : F[X]).natDegree)) :=
  sorry

open PowerSeries.WithPiTopology in
/-- Lemma 1.10.9: `∑_{λ ∈ Par} x^{|λ|} / c_f(λ) = ∏_{r ≥ 1} (1 - x/q^{rd})^{-1}`, `d = deg f`. -/
theorem hasProd_inv_centralizerCount (f : MonicIrreducible F) :
    HasProd (fun r : ℕ => (1 - PowerSeries.C
        ((Fintype.card F : ℝ) ^ ((r + 1) * (f : F[X]).natDegree))⁻¹ * PowerSeries.X)⁻¹)
      (PowerSeries.mk fun k => ∑ l : k.Partition, (centralizerCount F f ⟨k, l⟩ : ℝ)⁻¹) :=
  sorry

open PowerSeries.WithPiTopology in
/-- Corollary 1.10.10: `∑_n Ẑ_n x^n = ∏_{f ∈ I} ∏_{r ≥ 1} (1 - t_f x^{deg f}/q^{r deg f})^{-1}`,
for every real specialization of the `t_f`; each inner product over `r` converges. -/
theorem hasProd_matrixCycleIndicatorHat (t : MonicIrreducible F → ℝ) :
    (∀ f : MonicIrreducible F, Multipliable fun r : ℕ =>
        (1 - PowerSeries.C (t f / (Fintype.card F : ℝ) ^ ((r + 1) * (f : F[X]).natDegree)) *
          PowerSeries.X ^ (f : F[X]).natDegree)⁻¹) ∧
    HasProd (fun f : MonicIrreducible F => ∏' r : ℕ,
        (1 - PowerSeries.C (t f / (Fintype.card F : ℝ) ^ ((r + 1) * (f : F[X]).natDegree)) *
          PowerSeries.X ^ (f : F[X]).natDegree)⁻¹)
      (PowerSeries.mk fun n => MvPolynomial.aeval t (matrixCycleIndicatorHat F n)) :=
  sorry

open PowerSeries.WithPiTopology in
/-- Corollary 1.10.11(a), in the form its proof establishes before the substitution `q ↦ 1/q`:
`1/(1-x) = ∏_{n ≥ 1} ∏_{r ≥ 1} (1 - x^n/q^{rn})^{-β*(n, q)}`. (The printed form, with `q^{rn}`
in place of `q^{-rn}` and `β*(n, q)` unchanged, already fails at the coefficient of `x`.) Each
inner product over `r` converges. -/
theorem hasProd_one_sub_X_inv :
    (∀ n : ℕ, Multipliable fun r : ℕ =>
        ((1 - PowerSeries.C ((Fintype.card F : ℝ) ^ ((r + 1) * (n + 1)))⁻¹ *
          PowerSeries.X ^ (n + 1))⁻¹) ^ numMonicIrreducibleNeX F (n + 1)) ∧
    HasProd (fun n : ℕ => ∏' r : ℕ,
        ((1 - PowerSeries.C ((Fintype.card F : ℝ) ^ ((r + 1) * (n + 1)))⁻¹ *
          PowerSeries.X ^ (n + 1))⁻¹) ^ numMonicIrreducibleNeX F (n + 1))
      (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ :=
  sorry

/-- Corollary 1.10.11(b): the number of nilpotent `M ∈ Mat(n, q)` is `q^{n(n-1)}`. -/
theorem card_nilpotent (n : ℕ) :
    Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} = Fintype.card F ^ (n * (n - 1)) :=
  sorry

end

section

open Finset
variable (F : Type*) [Field F] [Fintype F] {n : ℕ}
variable {F}

/-- Proposition 1.10.12: the number `f(n, q)` of complete flags of `F_q^n` is `(n)!`. -/
theorem card_completeFlag (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (CompleteFlag F n) = (qFactorial ℕ n).eval (Fintype.card F) :=
  sorry

end

section

open Finset
variable (F : Type*) [Field F] [Fintype F]

/-- Lemma 1.10.14: the number `a_n` of `(α_1, …, α_n) ∈ (F_q^*)^n` with `∑ α_i = 0` is
`((q-1)^n + (q-1)(-1)^n)/q` (for `n = 0` this is `a_0 = 1`). -/
theorem card_units_sum_eq_zero (n : ℕ) :
    (Nat.card {α : Fin n → Fˣ // ∑ i, (α i : F) = 0} : ℚ) =
      (((Fintype.card F : ℚ) - 1) ^ n + ((Fintype.card F : ℚ) - 1) * (-1) ^ n) /
        Fintype.card F :=
  sorry

/-- Proposition 1.10.15: `γ_0(n, q) = #{A ∈ GL(n, q) : tr A = 0}` equals
`(γ(n, q) + (-1)^n (q-1) q^{C(n,2)})/q`. -/
theorem card_GL_trace_eq_zero (n : ℕ) :
    (Nat.card {A : GL (Fin n) F // Matrix.trace (A : Matrix (Fin n) (Fin n) F) = 0} : ℚ) =
      ((Nat.card (GL (Fin n) F) : ℚ) +
        (-1) ^ n * ((Fintype.card F : ℚ) - 1) * (Fintype.card F : ℚ) ^ n.choose 2) /
        Fintype.card F :=
  sorry

end

section

open Finset

/-- Theorem 2.1.1: the map `φ f (T) = ∑_{Y ⊇ T} f(Y)` on functions `2^S → K` is invertible, with
inverse `ψ f (T) = ∑_{Y ⊇ T} (-1)^{#(Y - T)} f(Y)`. -/
theorem supersetAltSum_leftInverse_and_rightInverse {S K : Type*} [Fintype S] [DecidableEq S]
    [AddCommGroup K] :
    Function.LeftInverse (supersetAltSum (S := S) (K := K)) supersetSum ∧
      Function.RightInverse (supersetAltSum (S := S) (K := K)) supersetSum :=
  sorry

/-- Proposition 2.2.2: if the number of `x ∈ B n` having at least the properties outside `T` is
`g(#T)` for every `n` and every `T ⊆ [n]`, then the number of `x ∈ B n` having none of the
properties is `Δ^n b(0)`, where `b(m) = #B m`. -/
theorem card_filter_eq_empty_eq_fwdDiff_iter {B : ℕ → Type*} [∀ n, Fintype (B n)]
    (P : (n : ℕ) → B n → Finset (Fin n)) (g : ℕ → ℕ)
    (hg : ∀ n (T : Finset (Fin n)), #{x | univ \ T ⊆ P n x} = g #T) (n : ℕ) :
    (#{x | P n x = ∅} : ℤ) = (fwdDiff 1)^[n] (fun m => (Fintype.card (B m) : ℤ)) 0 :=
  sorry

/-- Proposition 2.2.6: if `f_≤(T) = h(n) e(s_0, s_1) ⋯ e(s_k, s_{k+1})` for every
`T = {P_{s_1}, …, P_{s_k}}`, where `e(i, i) = 1` and `e(i, j) = 0` for `j < i`, then
`f_=(T) = h(n) det[e(s_i, s_{j+1})]_{i,j=0}^{k}`. -/
theorem weightExact_eq_mul_det {R : Type*} [CommRing R] {A : Type*} [Fintype A] {n : ℕ}
    (P : A → Finset (Fin n)) (w : A → R) (h : ℕ → R) (e : ℕ → ℕ → R)
    (he_diag : ∀ i, e i i = 1) (he_lt : ∀ i j, j < i → e i j = 0)
    (hf : ∀ T : Finset (Fin n), weightAtMost P w T =
      h n * ∏ i ∈ range (#T + 1), e (boundarySeq T i) (boundarySeq T (i + 1)))
    (T : Finset (Fin n)) :
    weightExact P w T =
      h n * (Matrix.of fun i j : Fin (#T + 1) =>
        e (boundarySeq T i) (boundarySeq T ((j : ℕ) + 1))).det :=
  sorry

end

section

open Finset Polynomial

/-- Theorem 2.3.1 (a): the hit polynomial of a board `B ⊆ [n] × [n]` is
`N_n(x) = ∑_k r_k(B) (n - k)! (x - 1)^k`. -/
theorem hitPolynomial_eq_sum_rookNumber {n : ℕ} (B : Finset (Fin n × Fin n)) :
    hitPolynomial B =
      ∑ k ∈ range (n + 1), C ((rookNumber B k * (n - k).factorial : ℕ) : ℤ) * (X - 1) ^ k :=
  sorry

/-- Theorem 2.3.1 (b): `N_0(B) = ∑_k (-1)^k r_k(B) (n - k)!`. -/
theorem hitNumber_zero_eq_sum_rookNumber {n : ℕ} (B : Finset (Fin n × Fin n)) :
    (hitNumber B 0 : ℤ) =
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((rookNumber B k * (n - k).factorial : ℕ) : ℤ) :=
  sorry

/-- Example 2.3.3: for `n ≥ 2`, the rook number `r_k(M_n)` of the ménage board is the number of
ways to choose `k` points, no two consecutive, from `2n` points on a circle. -/
theorem rookNumber_menageBoard {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    rookNumber (menageBoard n) k = #(circularNonconsecutive (2 * n) k) :=
  sorry

/-- Lemma 2.3.4: for `k < m`, the number of ways to choose `k` points, no two consecutive, from
`m` points on a circle is `m / (m - k) · C(m - k, k)`. -/
theorem card_circularNonconsecutive {m k : ℕ} (hk : k < m) :
    (#(circularNonconsecutive m k) : ℚ) = (m : ℚ) / ((m : ℚ) - k) * ((m - k).choose k : ℕ) :=
  sorry

/-- Corollary 2.3.5 (a): for `n ≥ 2`, the hit polynomial of the ménage board is
`N_n(x) = ∑_{k=0}^n 2n / (2n - k) · C(2n - k, k) (n - k)! (x - 1)^k`. -/
theorem hitPolynomial_menageBoard {n : ℕ} (hn : 2 ≤ n) :
    (hitPolynomial (menageBoard n)).map (Int.castRingHom ℚ) =
      ∑ k ∈ range (n + 1),
        C ((2 * n : ℚ) / (2 * n - k) * ((2 * n - k).choose k : ℕ) * ((n - k).factorial : ℕ)) *
          (X - 1) ^ k :=
  sorry

/-- Corollary 2.3.5 (b): for `n ≥ 2`, the number of `w ∈ S_n` with `w(i) ≠ i, i + 1 (mod n)`
for all `i` is `∑_{k=0}^n 2n / (2n - k) · C(2n - k, k) (n - k)! (-1)^k`. -/
theorem card_menage_perms {n : ℕ} (hn : 2 ≤ n) :
    (#{w : Equiv.Perm (Fin n) | ∀ i, w i ≠ i ∧ w i ≠ finRotate n i} : ℚ) =
      ∑ k ∈ range (n + 1),
        (2 * n : ℚ) / (2 * n - k) * ((2 * n - k).choose k : ℕ) * ((n - k).factorial : ℕ) *
          (-1) ^ k :=
  sorry

/-- Theorem 2.4.1: for a nondecreasing shape `b = (b_1, …, b_m)` with rook numbers `r_k` and
`s_i = b_i - i + 1`, `∑_k r_k (x)_{m-k} = ∏_{i=1}^m (x + s_i)`. -/
theorem sum_rookNumber_mul_descPochhammer_ferrersBoard {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) :
    ∑ k ∈ range (b.length + 1),
        C (rookNumber (ferrersBoard b) k : ℤ) * descPochhammer ℤ (b.length - k) =
      ∏ i : Fin b.length, (X + C ((b.get i : ℤ) - i)) :=
  sorry

/-- Corollary 2.4.2: the staircase board of shape `(0, 1, …, m - 1)` has `r_k = S(m, m - k)`. -/
theorem rookNumber_ferrersBoard_range {m k : ℕ} (hk : k ≤ m) :
    rookNumber (ferrersBoard (List.range m)) k = Nat.stirlingSecond m (m - k) :=
  sorry

/-- Corollary 2.4.3: two Ferrers boards of nondecreasing shapes `b`, `c` with the same number of
columns have the same rook polynomial iff their multisets of `s_i = b_i - i + 1` agree. -/
theorem rookPolynomial_ferrersBoard_eq_iff {b c : List ℕ} (hb : b.Pairwise (· ≤ ·))
    (hc : c.Pairwise (· ≤ ·)) (hbc : b.length = c.length) :
    rookPolynomial (ferrersBoard b) = rookPolynomial (ferrersBoard c) ↔
      (List.ofFn fun i : Fin b.length => (b.get i : ℤ) - i : Multiset ℤ) =
        (List.ofFn fun i : Fin c.length => (c.get i : ℤ) - i : Multiset ℤ) :=
  sorry

/-- Theorem 2.4.4: for `c` nondecreasing and `b = 0^{t-m} c` with `s_1 = 0` and `s_i < 0` for
`2 ≤ i ≤ t` (`s_i = b_i - i + 1`), if `a_i` of the `s_j` equal `-i` then
`f(c) = ∏_{i ≥ 1} ((a_i, a_{i+1}))`. -/
theorem numSameRook_eq_prod_multichoose {c : List ℕ} (hc : c.Pairwise (· ≤ ·)) {t : ℕ}
    (ht : c.length ≤ t) (hs₀ : (List.replicate (t - c.length) 0 ++ c).getD 0 0 = 0)
    (hs : ∀ i, 1 ≤ i → i < t → (List.replicate (t - c.length) 0 ++ c).getD i 0 < i) :
    numSameRook c = ∏ i ∈ Icc 1 t, Nat.multichoose
      #{j : Fin t | ((List.replicate (t - c.length) 0 ++ c).getD j 0 : ℤ) - j = -(i : ℤ)}
      #{j : Fin t |
        ((List.replicate (t - c.length) 0 ++ c).getD j 0 : ℤ) - j = -((i + 1 : ℕ) : ℤ)} :=
  sorry

/-- Corollary 2.4.5: for every nondecreasing shape `b` there is exactly one strictly increasing
shape `d` with positive entries whose Ferrers board has the same rook polynomial. -/
theorem existsUnique_strictMono_ferrersBoard {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) :
    ∃! d : List ℕ, d.Pairwise (· < ·) ∧ (∀ x ∈ d, 0 < x) ∧
      rookPolynomial (ferrersBoard d) = rookPolynomial (ferrersBoard b) :=
  sorry

end

section

open Finset PowerSeries PowerSeries.WithPiTopology

/-- Proposition 2.5.1: `∑ v(n) q^n = (∑_{n ≥ 0} (-1)^n q^{C(n+1, 2)}) ∏_{i ≥ 1} (1 - q^i)^{-2}`. -/
theorem powerSeries_numVPartitions_eq :
    PowerSeries.mk (fun n => (numVPartitions n : ℚ)) =
      (∑' n : ℕ, (-1) ^ n * X ^ ((n + 1).choose 2)) *
        ∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ 2 :=
  sorry

/-- Proposition 2.5.2: `∑ u(n) q^n + ∑ v(n) q^n = ∏_{i ≥ 1} (1 - q^i)^{-2}`. -/
theorem powerSeries_numUnimodal_add_numVPartitions :
    PowerSeries.mk (fun n => (numUnimodal n : ℚ)) +
        PowerSeries.mk (fun n => (numVPartitions n : ℚ)) =
      ∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ 2 :=
  sorry

/-- Corollary 2.5.3: `∑ u(n) q^n = (∑_{n ≥ 1} (-1)^{n-1} q^{C(n+1, 2)}) ∏_{i ≥ 1} (1 - q^i)^{-2}`,
the sum written over `n = k + 1`. -/
theorem powerSeries_numUnimodal_eq :
    PowerSeries.mk (fun n => (numUnimodal n : ℚ)) =
      (∑' k : ℕ, (-1) ^ k * X ^ ((k + 2).choose 2)) *
        ∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ 2 :=
  sorry

end

section

open Finset Function

/-- Equation (2.30): `f_=(∅) + ∑_{#Y odd} f_≥(Y) = ∑_{#Y even} f_≥(Y)`. -/
theorem sum_none_add_sum_odd_eq_sum_even {A S : Type*} [Fintype A] [Fintype S] [LinearOrder S]
    (P : A → Finset S) {G : Type*} [AddCommMonoid G] (w : A → G) :
    weightExact P w ∅ + ∑ Y : Finset S with Odd Y.card, weightAtLeast P w Y =
      ∑ Y : Finset S with Even Y.card, weightAtLeast P w Y :=
  sorry

/-- The number of fixed points of a sign-reversing involution `τ` of `X = X⁺ ⊔ X⁻` is
`∑_{x ∈ X} w(x)`, where `w = 1` on `X⁺` and `w = -1` on `X⁻` (p. 243). -/
theorem IsSignReversingInvolution.card_fixed_eq_sum {ι : Type*} [DecidableEq ι] {X : Finset ι}
    {pos : ι → Prop} [DecidablePred pos] {τ : ι → ι} (h : IsSignReversingInvolution X pos τ) :
    (#{x ∈ X | τ x = x} : ℤ) = ∑ x ∈ X, if pos x then 1 else -1 :=
  sorry

/-- The involution principle (p. 243): for sign-reversing involutions `τ`, `τ'` and a
sign-preserving bijection `f`, the map `g` restricts to a bijection `Fix τ → Fix τ'`. -/
theorem bijOn_involutionPrincipleMap {ι κ : Type*} [Fintype ι] [Fintype κ] {pos : ι → Prop}
    {pos' : κ → Prop} {τ : ι → ι} {τ' : κ → κ} {f : ι ≃ κ}
    (hτ : IsSignReversingInvolution univ pos τ) (hτ' : IsSignReversingInvolution univ pos' τ')
    (hf : ∀ x, pos' (f x) ↔ pos x) :
    Set.BijOn (involutionPrincipleMap τ τ' f) (fixedPoints τ) (fixedPoints τ') :=
  sorry

/-- Sieve equivalence (p. 244): for bijections `f : X → X'` and `g : Y → Y'` with `X` finite,
the map `h` restricts to a bijection `X - Y → X' - Y'`. -/
theorem bijOn_sieveEquivalenceMap {ι κ : Type*} [Finite ι] {Y : Set ι} {Y' : Set κ}
    (f : ι ≃ κ) (g : Y ≃ Y') : Set.BijOn (sieveEquivalenceMap Y Y' f g) Yᶜ Y'ᶜ :=
  sorry

end

section

open Finset

/-- Theorem 2.7.1: if `B(w(α), β, γ, w(δ))` is empty for every permutation `w ≠ id`, then
`B(α, β, γ, δ) = det [h(α_j - β_i; γ_i, δ_j)]_{i,j=1}^n`. -/
theorem nonintersectingWeight_eq_det {n : ℕ} (α β γ δ : Fin n → ℕ)
    (h : ∀ w : Equiv.Perm (Fin n), w ≠ 1 → nonintersectingNPaths (α ∘ w) β γ (δ ∘ w) = ∅) :
    nonintersectingWeight α β γ δ =
      (Matrix.of fun i j => chainSum ((α j : ℤ) - β i) (γ i) (δ j)).det :=
  sorry

end

section

open Finset
variable {α : Type*} [PartialOrder α]

/-- `t` covers `s` iff `s < t` and the interval `[s,t]` is `{s,t}`. -/
theorem covBy_iff_lt_and_Icc_eq {s t : α} : s ⋖ t ↔ s < t ∧ Set.Icc s t = {s, t} :=
  sorry

/-- A finite chain `t₀ < t₁ < ⋯ < tₙ` is saturated iff `tᵢ₋₁ ⋖ tᵢ` for `1 ≤ i ≤ n`. -/
theorem isSaturatedChain_range_iff (p : LTSeries α) :
    IsSaturatedChain (Set.range p) ↔ ∀ i : Fin p.length, p i.castSucc ⋖ p i.succ :=
  sorry

end

section

open Order
variable {α : Type*} [PartialOrder α]

/-- If `P` is finite and graded of rank `n`, its rank function `ρ` satisfies `ρ(s) = 0` for `s`
minimal, `ρ(t) = ρ(s) + 1` whenever `s ⋖ t`, and `ρ(s) ≤ n` for every `s`. -/
theorem posetRank_spec_of_isGradedOfRank [Finite α] {n : ℕ} (hP : IsGradedOfRank α n) :
    (∀ s : α, IsMin s → posetRank s = 0) ∧
      (∀ s t : α, s ⋖ t → posetRank t = posetRank s + 1) ∧ ∀ s : α, posetRank s ≤ n :=
  sorry

/-- The rank function of a finite graded poset is unique: any `ρ : P → ℕ` with `ρ(s) = 0` for `s`
minimal and `ρ(t) = ρ(s) + 1` whenever `s ⋖ t` is `posetRank`. -/
theorem eq_posetRank_of_isGradedOfRank [Finite α] {n : ℕ} (hP : IsGradedOfRank α n)
    (ρ : α → ℕ) (h₀ : ∀ s : α, IsMin s → ρ s = 0) (h₁ : ∀ s t : α, s ⋖ t → ρ t = ρ s + 1) :
    ρ = posetRank :=
  sorry

/-- In a graded poset, the length of an interval `[s,t]` is `ρ(t) - ρ(s)`. -/
theorem intervalLength_eq_posetRank_sub (hP : IsGraded α) {s t : α} (hst : s ≤ t) :
    intervalLength s t = posetRank t - posetRank s :=
  sorry

end

section

variable {α : Type*} [PartialOrder α]

/-- The correspondence (3.2): in a finite poset, `A ↦ ⟨A⟩ = {s : s ≤ t for some t ∈ A}` is a
bijection from the antichains to the order ideals, and an antichain `A` generates the order ideal
`I` exactly when `A` is the set of maximal elements of `I`. -/
theorem bijective_lowerClosure_antichain [Finite α] :
    Function.Bijective (fun A : {A : Set α // IsAntichain (· ≤ ·) A} => lowerClosure A.1) ∧
      ∀ (A : {A : Set α // IsAntichain (· ≤ ·) A}) (I : LowerSet α),
        lowerClosure A.1 = I ↔ A.1 = {x | Maximal (· ∈ I) x} :=
  sorry

end

section

open Finset Polynomial

/-- The lattice of subspaces of `Fⁿ` is graded of rank `n` (for any field `F`). -/
theorem isGradedOfRank_submodule (F : Type*) [Field F] (n : ℕ) :
    IsGradedOfRank (Submodule F (Fin n → F)) n :=
  sorry

/-- In the lattice of subspaces of `Fⁿ`, a subspace `W` has rank `dim W` (for any field `F`). -/
theorem posetRank_submodule {F : Type*} [Field F] {n : ℕ} (W : Submodule F (Fin n → F)) :
    posetRank W = Module.finrank F W :=
  sorry

end

section

open Order
variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- If `P` is graded of rank `m` and `Q` is graded of rank `n`, then `P × Q` is graded of rank
`m + n`. -/
theorem isGradedOfRank_prod [Finite α] [Finite β] {m n : ℕ} (hP : IsGradedOfRank α m)
    (hQ : IsGradedOfRank β n) : IsGradedOfRank (α × β) (m + n) :=
  sorry

end

section

variable (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **`L(S)` is a geometric lattice** (p. 288, "a basic example of a geometric lattice"): for a
finite set `S` of vectors in a vector space over a division ring `K`, the lattice of the sets
`S ∩ W`, `W` a linear subspace, is semimodular and atomistic. -/
theorem isGeometricLattice_flats (S : Finset V) : IsGeometricLattice (Flats K S) :=
  sorry

end

section

variable {α : Type*}
variable [PartialOrder α]

/-- **Proposition 3.3.1** (p. 286). A finite meet-semilattice with a `1̂` is a lattice. -/
theorem isLatticePoset_of_finite_of_isMeetSemilatticePoset [Finite α]
    (hP : IsMeetSemilatticePoset α) (h1 : ∃ t : α, IsTop t) : IsLatticePoset α :=
  sorry

/-- **Proposition 3.3.1**, dual form (p. 286). A finite join-semilattice with a `0̂` is a
lattice. -/
theorem isLatticePoset_of_finite_of_isJoinSemilatticePoset [Finite α]
    (hP : IsJoinSemilatticePoset α) (h0 : ∃ t : α, IsBot t) : IsLatticePoset α :=
  sorry

end

section

variable {α : Type*}
variable [Lattice α]

/-- The dual of a lattice (p. 285): `L*` is a lattice whose join is the meet of `L` and whose
meet is the join of `L`. -/
theorem isLatticePoset_orderDual_and_isLUB_toDual_inf :
    IsLatticePoset αᵒᵈ ∧ ∀ s t : α,
      IsLUB {OrderDual.toDual s, OrderDual.toDual t} (OrderDual.toDual (s ⊓ t)) ∧
        IsGLB {OrderDual.toDual s, OrderDual.toDual t} (OrderDual.toDual (s ⊔ t)) :=
  sorry

/-- Every finite nonempty lattice has a `0̂` and a `1̂` (p. 285). -/
theorem exists_isBot_and_exists_isTop_of_finite [Finite α] [Nonempty α] :
    (∃ b : α, IsBot b) ∧ ∃ t : α, IsTop t :=
  sorry

/-- **Proposition 3.3.2** (pp. 286-287). For a finite nonempty lattice `L`, the following are
equivalent: (i) `L` is graded and its rank function satisfies
`ρ(s) + ρ(t) ≥ ρ(s ∧ t) + ρ(s ∨ t)`; (ii) if `s` and `t` both cover `s ∧ t`, then `s ∨ t`
covers both `s` and `t`. -/
theorem exists_isGradedOfRank_and_posetRank_inf_add_posetRank_sup_le_iff [Finite α]
    [Nonempty α] :
    ((∃ n, IsGradedOfRank α n) ∧
        ∀ s t : α, posetRank (s ⊓ t) + posetRank (s ⊔ t) ≤ posetRank s + posetRank t) ↔
      ∀ s t : α, s ⊓ t ⋖ s → s ⊓ t ⋖ t → s ⋖ s ⊔ t ∧ t ⋖ s ⊔ t :=
  sorry

/-- **(3.6)** (p. 287). A finite nonempty lattice is modular (upper and lower semimodular) if and
only if it is graded and its rank function satisfies `ρ(s) + ρ(t) = ρ(s ∧ t) + ρ(s ∨ t)`. -/
theorem isWeakModular_iff_exists_isGradedOfRank_and_posetRank_add_eq [Finite α] [Nonempty α] :
    IsWeakUpperModularLattice α ∧ IsWeakLowerModularLattice α ↔
      (∃ n, IsGradedOfRank α n) ∧
        ∀ s t : α, posetRank s + posetRank t = posetRank (s ⊓ t) + posetRank (s ⊔ t) :=
  sorry

/-- **(3.7)** (p. 287). A finite lattice is modular (upper and lower semimodular) if and only if
`s ∨ (t ∧ u) = (s ∨ t) ∧ u` for all `s, t, u` with `s ≤ u`. -/
theorem isWeakModular_iff_forall_sup_inf_eq [Finite α] :
    IsWeakUpperModularLattice α ∧ IsWeakLowerModularLattice α ↔
      ∀ s t u : α, s ≤ u → s ⊔ t ⊓ u = (s ⊔ t) ⊓ u :=
  sorry

/-- **Proposition 3.3.3** (p. 288). A finite semimodular lattice is relatively complemented if and
only if it is atomic. -/
theorem isRelativelyComplemented_iff_isAtomistic [Finite α] [OrderBot α]
    [IsWeakUpperModularLattice α] :
    IsRelativelyComplemented α ↔ IsAtomistic α :=
  sorry

end

section

variable {α : Type*}

/-- `B_n(q)` is modular (p. 287): the lattice of subspaces of `F^n`, `F` a finite field, is both
semimodular and lower semimodular. -/
theorem isWeakUpperModularLattice_and_isWeakLowerModularLattice_submodule (F : Type*) [Field F]
    [Finite F] (n : ℕ) :
    IsWeakUpperModularLattice (Submodule F (Fin n → F)) ∧
      IsWeakLowerModularLattice (Submodule F (Fin n → F)) :=
  sorry

end

section

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- `J(P)` is a distributive lattice (p. 290), with `I ∨ I' = I ∪ I'`, `I ∧ I' = I ∩ I'` and
`0̂ = ∅`. The lattice is Mathlib's `LowerSet.completelyDistribLattice`. -/
theorem lowerSet_distrib_coe_sup_coe_inf_coe_bot :
    (∀ I I' I'' : LowerSet α, I ⊔ I' ⊓ I'' = (I ⊔ I') ⊓ (I ⊔ I'')) ∧
      (∀ I I' I'' : LowerSet α, I ⊓ (I' ⊔ I'') = I ⊓ I' ⊔ I ⊓ I'') ∧
      (∀ I I' : LowerSet α, ((I ⊔ I' : LowerSet α) : Set α) = (I : Set α) ∪ I') ∧
      (∀ I I' : LowerSet α, ((I ⊓ I' : LowerSet α) : Set α) = (I : Set α) ∩ I') ∧
      ((⊥ : LowerSet α) : Set α) = ∅ :=
  sorry

/-- **Theorem 3.4.1** (FTFDL, existence, p. 290). A finite distributive lattice `L` with a `0̂` is
isomorphic to `J(P)`, `P` the subposet of its join-irreducibles, by `t ↦ {s ∈ P : s ≤ t}`. This is
Mathlib's `OrderIso.lowerSetSupIrred`. -/
theorem exists_orderIso_lowerSet_supIrred {L : Type*} [DistribLattice L] [Finite L] [OrderBot L] :
    ∃ e : L ≃o LowerSet {a : L // SupIrred a},
      ∀ t : L, (e t : Set {a : L // SupIrred a}) = {s : {a : L // SupIrred a} | (s : L) ≤ t} :=
  sorry

/-- **Proposition 3.4.2** (first sentence, p. 290). For a finite poset `P`, `s ↦ Λ_s` is an
isomorphism from `P` onto the subposet of join-irreducibles of `J(P)`. This is Mathlib's
`OrderIso.supIrredLowerSet`. -/
theorem exists_orderIso_supIrred_lowerSet [Finite α] :
    ∃ e : α ≃o {I : LowerSet α // SupIrred I}, ∀ s : α, (e s : LowerSet α) = LowerSet.Iic s :=
  sorry

/-- **Theorem 3.4.1** (FTFDL, uniqueness, p. 290). The finite poset `P` with `L ≅ J(P)` is unique
up to isomorphism. -/
theorem nonempty_orderIso_of_orderIso_lowerSet {L : Type*} [PartialOrder L] [Finite α]
    [Finite β] (e₁ : L ≃o LowerSet α) (e₂ : L ≃o LowerSet β) : Nonempty (α ≃o β) :=
  sorry

/-- **Proposition 3.4.2** (second sentence, p. 290). For finite posets `P` and `Q`,
`J(P) ≅ J(Q)` if and only if `P ≅ Q`. -/
theorem nonempty_orderIso_lowerSet_iff [Finite α] [Finite β] :
    Nonempty (LowerSet α ≃o LowerSet β) ↔ Nonempty (α ≃o β) :=
  sorry

/-- **Proposition 3.4.3** (first sentence, p. 291). `J_f(P)` is a finitary distributive lattice:
it is distributive (`Sublattice.instDistribLatticeCoe`), has a `0̂` (the empty order ideal,
`instOrderBotFiniteLowerSets`), and is locally finite. The book's hypothesis that every
principal order ideal of `P` is finite is not needed. -/
theorem finite_Icc_finiteLowerSets (I J : finiteLowerSets α) : (Set.Icc I J).Finite :=
  sorry

/-- **Proposition 3.4.3** (converse, p. 291). Let `L` be a finitary distributive lattice and `P`
its subposet of join-irreducibles. Then every principal order ideal of `P` is finite, and
`t ↦ I_t = {s ∈ P : s ≤ t}` is an isomorphism `L ≅ J_f(P)`. -/
theorem finiteLowerSets_finitary_representation (L : Type*) [DistribLattice L] [OrderBot L]
    [LocallyFiniteOrder L] :
    (∀ t : {a : L // SupIrred a}, (Set.Iic t).Finite) ∧
      ∃ e : L ≃o finiteLowerSets {a : L // SupIrred a},
        ∀ t : L, (((e t : LowerSet {a : L // SupIrred a})) : Set {a : L // SupIrred a}) =
          {s : {a : L // SupIrred a} | (s : L) ≤ t} :=
  sorry

/-- The covers of an order ideal (p. 291): `I ⋖ J` in `J(P)` iff `J = I ∪ {t}` for some minimal
element `t` of `P - I`. -/
theorem covBy_iff_exists_minimal_insert {I J : LowerSet α} :
    I ⋖ J ↔ ∃ t, Minimal (fun s => s ∉ I) t ∧ (J : Set α) = insert t (I : Set α) :=
  sorry

/-- **Proposition 3.4.5** (first sentence, p. 291). If `P` has `n` elements, then `J(P)` is
graded of rank `n`. -/
theorem isGradedOfRank_lowerSet [Finite α] {n : ℕ} (hn : Nat.card α = n) :
    IsGradedOfRank (LowerSet α) n :=
  sorry

/-- **Proposition 3.4.5** (second sentence, p. 291). The rank of an order ideal `I` is `#I`;
stated for every finite order ideal of an arbitrary poset. -/
theorem posetRank_lowerSet {I : LowerSet α} (hI : (I : Set α).Finite) :
    posetRank I = Nat.card I :=
  sorry

end

section

variable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

/-- **Proposition 3.5.1**, (a) = (b) (p. 295). The number of order-preserving maps `σ : P → m`
equals the number of multichains `0̂ = I₀ ≤ I₁ ≤ ⋯ ≤ I_m = 1̂` of length `m` in `J(P)`. -/
theorem numOrderPreservingMaps_eq_multichainCount (m : ℕ) :
    numOrderPreservingMaps α m = multichainCount (⊥ : LowerSet α) ⊤ m :=
  sorry

/-- **Proposition 3.5.1**, (a) = (c) (p. 295). For `m ≥ 1`, the number of order-preserving maps
`σ : P → m` equals the number of order ideals of `P × (m - 1)`. -/
theorem numOrderPreservingMaps_eq_card_lowerSet_prod {m : ℕ} (hm : 1 ≤ m) :
    numOrderPreservingMaps α m = Fintype.card (LowerSet (α × Fin (m - 1))) :=
  sorry

/-- **Proposition 3.5.2** (p. 295). The number of surjective order-preserving maps `σ : P → m`
equals the number of chains `0̂ = I₀ < I₁ < ⋯ < I_m = 1̂` of length `m` in `J(P)`. -/
theorem numSurjOrderPreservingMaps_eq_chainCount (m : ℕ) :
    numSurjOrderPreservingMaps α m = chainCount (⊥ : LowerSet α) ⊤ m :=
  sorry

/-- The number `e(P)` of linear extensions of `P` equals the number of maximal chains of `J(P)`
(p. 295). -/
theorem numLinearExtensions_eq_numMaxChains_lowerSet :
    numLinearExtensions α = numMaxChains (LowerSet α) :=
  sorry

end

section

open Finset IncidenceAlgebra
variable {𝕜 α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- Proposition 3.6.2 (a)-(d), over a division ring (the book takes a field): for `f ∈ I(P,K)`
the following are equivalent: `f` has a left inverse; `f` has a right inverse; `f` has a two-sided
inverse; `f(t,t) ≠ 0` for all `t ∈ P`. -/
theorem tfae_exists_inverse_incidenceAlgebra [DivisionRing 𝕜] (f : IncidenceAlgebra 𝕜 α) :
    List.TFAE [∃ g, g * f = 1, ∃ g, f * g = 1, ∃ g, g * f = 1 ∧ f * g = 1,
      ∀ t, f t t ≠ 0] :=
  sorry

/-- The proof of Proposition 3.6.2 over an arbitrary (not necessarily commutative) ring `R`:
`f ∈ I(P,R)` is a unit if and only if every diagonal value `f(t,t)` is a unit of `R`. -/
theorem isUnit_incidenceAlgebra_iff [Ring 𝕜] (f : IncidenceAlgebra 𝕜 α) :
    IsUnit f ↔ ∀ t, IsUnit (f t t) :=
  sorry

/-- Proposition 3.6.2, "Moreover": `f⁻¹(s,u)` depends only on the poset `[s,u]` (and on the
restriction of `f` to its intervals). If `e : [s,u] ≅ [s',u']` is an order isomorphism, `f` and
`f'` are invertible elements of `I(P)` and `I(P')` with `f(x,y) = f'(e x, e y)` for all
`x, y ∈ [s,u]`, then `f⁻¹(s,u) = f'⁻¹(s',u')`. Stated over any ring. -/
theorem units_inv_apply_eq_of_orderIso [Ring 𝕜] {β : Type*} [PartialOrder β]
    [LocallyFiniteOrder β] [DecidableEq β] (f : (IncidenceAlgebra 𝕜 α)ˣ)
    (f' : (IncidenceAlgebra 𝕜 β)ˣ) {s u : α} {s' u' : β} (e : Set.Icc s u ≃o Set.Icc s' u')
    (hf : ∀ x y : Set.Icc s u,
      (f : IncidenceAlgebra 𝕜 α) x y = (f' : IncidenceAlgebra 𝕜 β) (e x) (e y)) :
    (↑f⁻¹ : IncidenceAlgebra 𝕜 α) s u = (↑f'⁻¹ : IncidenceAlgebra 𝕜 β) s' u' :=
  sorry

end

section

open Finset IncidenceAlgebra
variable {𝕜 α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
variable [DecidableLE α]

/-- For `k ∈ ℕ` (`k = 0` included, `ζ⁰ = δ`), `ζ^k(s,u)` is the number of multichains
`s = s₀ ≤ s₁ ≤ ⋯ ≤ s_k = u` of length `k` from `s` to `u`. -/
theorem zeta_pow_apply [Semiring 𝕜] (k : ℕ) (s u : α) :
    (zeta 𝕜 ^ k : IncidenceAlgebra 𝕜 α) s u = multichainCount s u k :=
  sorry

/-- For `k ∈ ℕ` (`k = 0` included), `(ζ - 1)^k(s,u)` is the number of chains
`s = s₀ < s₁ < ⋯ < s_k = u` of length `k` from `s` to `u`. -/
theorem zeta_sub_one_pow_apply [Ring 𝕜] (k : ℕ) (s u : α) :
    ((zeta 𝕜 - 1) ^ k : IncidenceAlgebra 𝕜 α) s u = chainCount s u k :=
  sorry

/-- `(ζ - 1)^k(u,v) = 0` whenever `#[u,v] ≤ k` (a chain of length `k` has `k + 1` distinct
elements of `[u,v]`). -/
theorem zeta_sub_one_pow_apply_eq_zero [Ring 𝕜] {k : ℕ} {u v : α} (h : #(Icc u v) ≤ k) :
    ((zeta 𝕜 - 1) ^ k : IncidenceAlgebra 𝕜 α) u v = 0 :=
  sorry

/-- The book's form (p. 301): if `ℓ` is the length of the longest chain of `[s,t]`, then
`(ζ - 1)^k(u,v) = 0` for all `k > ℓ` and all `s ≤ u ≤ v ≤ t`. -/
theorem zeta_sub_one_pow_apply_eq_zero_of_intervalLength_lt [Ring 𝕜] {k : ℕ} {s t u v : α}
    (hk : intervalLength s t < k) (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    ((zeta 𝕜 - 1) ^ k : IncidenceAlgebra 𝕜 α) u v = 0 :=
  sorry

/-- `2 - ζ` is invertible in `I(P)`, and `(2 - ζ)⁻¹(s,t)` is the total number of chains
`s = s₀ < s₁ < ⋯ < s_k = t` from `s` to `t` (of any length `k`). Stated over any ring. -/
theorem exists_two_sub_zeta_inv [Ring 𝕜] :
    ∃ g : IncidenceAlgebra 𝕜 α, (2 - zeta 𝕜) * g = 1 ∧ g * (2 - zeta 𝕜) = 1 ∧
      ∀ s t, g s t = totalChainCount s t :=
  sorry

end

section

open Finset IncidenceAlgebra
variable {𝕜 α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- `μ(s,u)` depends only on the poset `[s,u]`: an order isomorphism `[s,u] ≅ [s',u']`, with
`s, u` in `P` and `s', u'` in a possibly different locally finite poset `Q`, gives
`μ_P(s,u) = μ_Q(s',u')`. -/
theorem mu_eq_of_orderIso [Ring 𝕜] {β : Type*} [PartialOrder β] [LocallyFiniteOrder β]
    [DecidableEq β] {s u : α} {s' u' : β} (e : Set.Icc s u ≃o Set.Icc s' u') :
    mu 𝕜 s u = mu 𝕜 s' u' :=
  sorry

/-- **Möbius inversion formula** (Proposition 3.7.1). Let `P` be a poset in which every
principal order ideal `Λ_t` is finite, and `f, g : P → 𝕜` with `𝕜` a ring. Then
`g(t) = ∑_{s ≤ t} f(s)` for all `t` if and only if `f(t) = ∑_{s ≤ t} g(s) μ(s,t)` for all `t`. -/
theorem moebius_inversion_Iic_iff [Ring 𝕜] [LocallyFiniteOrderBot α] (f g : α → 𝕜) :
    (∀ t, g t = ∑ s ∈ Iic t, f s) ↔ ∀ t, f t = ∑ s ∈ Iic t, g s * mu 𝕜 s t :=
  sorry

/-- **Möbius inversion formula, dual form** (Proposition 3.7.2). Let `P` be a poset in which
every principal dual order ideal `V_s` is finite, and `f, g : P → 𝕜` with `𝕜` a ring. Then
`g(s) = ∑_{t ≥ s} f(t)` for all `s` if and only if `f(s) = ∑_{t ≥ s} μ(s,t) g(t)` for all `s`. -/
theorem moebius_inversion_Ici_iff [Ring 𝕜] [LocallyFiniteOrderTop α] (f g : α → 𝕜) :
    (∀ s, g s = ∑ t ∈ Ici s, f t) ↔ ∀ s, f s = ∑ t ∈ Ici s, mu 𝕜 s t * g t :=
  sorry

end

section

open Finset IncidenceAlgebra

/-- Proposition 3.8.2 (the product theorem): for locally finite posets `P` and `Q`,
`μ_{P×Q}((s,t),(s',t')) = μ_P(s,s') μ_Q(t,t')`, for all pairs (the hypothesis
`(s,t) ≤ (s',t')` of the book is not needed). -/
theorem mu_prod_apply {𝕜 α β : Type*} [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLE α] [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    [DecidableLE β] (x y : α × β) :
    mu 𝕜 x y = mu 𝕜 x.1 y.1 * mu 𝕜 x.2 y.2 :=
  sorry

/-- Example 3.8.3: in the poset of finite subsets of a set `X` ordered by inclusion (in
particular in `B_n`), `μ(T,S) = (-1)^{#(S - T)}` if `T ⊆ S`, and `μ(T,S) = 0` otherwise. -/
theorem mu_finset {X : Type*} [DecidableEq X] (T S : Finset X) :
    mu ℤ T S = if T ⊆ S then (-1) ^ #(S \ T) else 0 :=
  sorry

/-- Example 3.8.3, (3.18): if the interval `[s,t]` of a locally finite poset is isomorphic to
the boolean algebra `B_k`, then `μ(s,t) = (-1)^k`. -/
theorem mu_eq_neg_one_pow_of_orderIso_finset {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] {s t : α} {k : ℕ} (e : Set.Icc s t ≃o Finset (Fin k)) :
    mu ℤ s t = (-1) ^ k :=
  sorry

/-- The boolean algebra `B_n` is Eulerian. -/
theorem isEulerian_finset_fin (n : ℕ) : IsEulerian (Finset (Fin n)) :=
  sorry

end

section

open Finset IncidenceAlgebra

/-- Philip Hall's theorem for an interval: in a locally finite poset, for `s ≤ t`,
`μ(s,t) = ∑_{i ≥ 0} (-1)^i c_i`, where `c_i` is the number of chains `s = t₀ < ⋯ < tᵢ = t` of
length `i` (a chain of `[s,t]` has at most `#[s,t]` elements, so the sum stops at `#[s,t] - 1`). -/
theorem mu_eq_sum_chainCount {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (s t : α) (h : s ≤ t) :
    mu ℤ s t = ∑ i ∈ range #(Icc s t), (-1) ^ i * (chainCount s t i : ℤ) :=
  sorry

/-- Philip Hall's theorem (Proposition 3.8.5, (3.21)): for a finite poset `P`, with `P̂` the poset
`P` with a new `0̂` and `1̂` adjoined and `cᵢ` the number of chains `0̂ = t₀ < ⋯ < tᵢ = 1̂` of
length `i` in `P̂`, `μ_P̂(0̂,1̂) = c₀ - c₁ + c₂ - c₃ + ⋯` (here `c₀ = 0`, `c₁ = 1`, and `cᵢ = 0` for
`i ≥ #P + 2`). -/
theorem mu_hat_bot_top_eq_sum_chainCount {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] :
    mu ℤ (⊥ : Hat P) ⊤ =
      ∑ i ∈ range (Fintype.card P + 2), (-1) ^ i * (chainCount (⊥ : Hat P) ⊤ i : ℤ) :=
  sorry

/-- Proposition 3.8.6: for a finite poset `P`, `μ_P̂(0̂,1̂)` equals the reduced Euler
characteristic `χ̃(Δ(P))` of the order complex of `P`. -/
theorem mu_hat_bot_top_eq_reducedEulerChar {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [DecidableLE P] :
    mu ℤ (⊥ : Hat P) ⊤ = reducedEulerChar (orderComplex P) :=
  sorry

end

section

open Finset IncidenceAlgebra MeetMonoid
variable {L : Type*} [Lattice L] [BoundedOrder L] (K : Type*) [CommRing K]

/-- **Theorem 3.9.2.** For a finite lattice `L`, the `K`-linear map `θ : A(L, K) → K ^ L` with
`θ(δ_t) = δ'_t` (the unit vector at `t`) is an isomorphism of `K`-algebras. -/
theorem exists_algEquiv_moebiusDelta [Fintype L] [DecidableEq L] [DecidableLE L]
    [LocallyFiniteOrder L] :
    ∃ θ : MoebiusAlgebra L K ≃ₐ[K] (L → K), ∀ t, θ (moebiusDelta K t) = Pi.single t 1 :=
  sorry

/-- **Corollary 3.9.3** (Weisner's theorem). If `a ≠ 1̂` in a finite lattice, then
`∑_{t : t ⊓ a = 0̂} μ(t, 1̂) = 0`. (The book's "at least two elements" follows from `a ≠ 1̂`.) -/
theorem sum_mu_top_of_inf_eq_bot [Fintype L] [DecidableEq L] [LocallyFiniteOrder L] {a : L}
    (ha : a ≠ ⊤) :
    ∑ t with t ⊓ a = ⊥, mu ℤ t (⊤ : L) = 0 :=
  sorry

/-- **Corollary 3.9.4** (the Crosscut Theorem, (3.32)). Let `X ⊆ L` with `1̂ ∉ X` such that every
`s ≠ 1̂` lies below some element of `X`. Then `μ(0̂, 1̂) = ∑_k (-1) ^ k N_k`, where `N_k` is the
number of `k`-element subsets of `X` with meet `0̂`. -/
theorem mu_bot_top_eq_sum_crosscut [DecidableEq L] [LocallyFiniteOrder L] (X : Finset L)
    (hX : ⊤ ∉ X)
    (hcov : ∀ s, s ≠ ⊤ → ∃ t ∈ X, s ≤ t) :
    mu ℤ (⊥ : L) ⊤ =
      ∑ k ∈ range (#X + 1), (-1) ^ k * (#{Y ∈ X.powersetCard k | Y.inf id = ⊥} : ℤ) :=
  sorry

/-- The dual Crosscut Theorem: if `0̂ ∉ X` and every `s ≠ 0̂` lies above some element of `X`, then
`μ(0̂, 1̂) = ∑_k (-1) ^ k` times the number of `k`-element subsets of `X` with join `1̂`. -/
theorem mu_bot_top_eq_sum_crosscut_dual [DecidableEq L] [LocallyFiniteOrder L] (X : Finset L)
    (hX : ⊥ ∉ X)
    (hcov : ∀ s, s ≠ ⊥ → ∃ t ∈ X, t ≤ s) :
    mu ℤ (⊥ : L) ⊤ =
      ∑ k ∈ range (#X + 1), (-1) ^ k * (#{Y ∈ X.powersetCard k | Y.sup id = ⊤} : ℤ) :=
  sorry

open Classical in
/-- **Corollary 3.9.5.** If `0̂` is not the meet of the coatoms of a finite lattice `L`, then
`μ(0̂, 1̂) = 0`. -/
theorem mu_bot_top_eq_zero_of_inf_coatoms_ne_bot [Fintype L] [DecidableEq L] [LocallyFiniteOrder L]
    (h : ({t | IsCoatom t} : Finset L).inf id ≠ ⊥) : mu ℤ (⊥ : L) ⊤ = 0 :=
  sorry

open Classical in
/-- **Corollary 3.9.5**, dual form. If `1̂` is not the join of the atoms of a finite lattice `L`,
then `μ(0̂, 1̂) = 0`. -/
theorem mu_bot_top_eq_zero_of_sup_atoms_ne_top [Fintype L] [DecidableEq L] [LocallyFiniteOrder L]
    (h : ({t | IsAtom t} : Finset L).sup id ≠ ⊤) : mu ℤ (⊥ : L) ⊤ = 0 :=
  sorry

end

section

open Finset IncidenceAlgebra
variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- **Proposition 3.10.1.** The Möbius function of a finite semimodular lattice alternates in
sign: `(-1) ^ ℓ(s, t) μ(s, t) ≥ 0` for all `s ≤ t`. -/
theorem mu_alternates_of_isWeakUpperModularLattice [DecidableEq L] [LocallyFiniteOrder L]
    [IsWeakUpperModularLattice L] : MobiusAlternates L :=
  sorry

end

section

open _root_.Module Polynomial Finset
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
open EnumerativeCombinatorics.Arrangement
variable (A : Arrangement K V)

/-- **Proposition 3.11.2**, second sentence (p. 322): for any arrangement `A` and `s ≤ t` in
`L(A)`, the interval `[s, t]` is a (finite) geometric lattice. -/
theorem Arrangement.isGeometricPoset_Icc [FiniteDimensional K V] (s t : A.L) (hst : s ≤ t) :
    IsGeometricPoset (Set.Icc s t) :=
  sorry

/-- **Proposition 3.11.2**, first sentence (p. 322): if `A` is central, then `L(A)` is a
(finite) geometric lattice. -/
theorem Arrangement.isGeometricPoset_of_isCentral [FiniteDimensional K V] (hA : A.IsCentral) :
    IsGeometricPoset A.L :=
  sorry

open Classical in
/-- **Proposition 3.11.3** (Whitney's formula, (3.42), p. 323): for an arrangement `A` in an
`n`-dimensional space, `χ_A(x) = ∑_{B ⊆ A central} (-1)^{#B} x^{n - rank(B)}`. -/
theorem Arrangement.charPoly_eq_sum_central [FiniteDimensional K V] :
    A.charPoly = ∑ B ∈ A.hyperplanes.powerset with A.IsCentralSubset B,
      C ((-1 : ℤ) ^ #B) * X ^ (A.dim - A.rankOf B) :=
  sorry

/-- **Proposition 3.11.5** (deletion-restriction, p. 324): for a triple `(A, A', A'')` with
distinguished hyperplane `H₀`, `χ_A(x) = χ_{A'}(x) - χ_{A''}(x)`. The book states it for real
arrangements; the statement and proof hold over any field. -/
theorem Arrangement.charPoly_eq_deletion_sub_restrict [FiniteDimensional K V]
    {H₀ : AffineSubspace K V}
    (h : H₀ ∈ A.hyperplanes) :
    A.charPoly = (A.deletion H₀).charPoly -
      (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).charPoly :=
  sorry

end

section

universe u
open _root_.Module Polynomial Finset
open EnumerativeCombinatorics.IntArrangement
variable {n : ℕ} {ι : Type*} [Fintype ι] (D : IntArrangement n ι) (K : Type*) [Field K]

/-- **Proposition 3.11.9** (p. 328): an arrangement defined over `ℤ` has good reduction for all
but finitely many primes `p`. For every field `K` of characteristic zero there is `N` such that
for every prime `p > N` and every field `F` of characteristic `p`, no normal `α_i` vanishes in
`F` and `L(A_K) ≅ L(A_F)`. -/
theorem IntArrangement.eventually_hasGoodReduction [CharZero K] :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∀ (F : Type u) [Field F] [CharP F p],
      ∃ hF : ∀ i, (fun j => (D.α i j : F)) ≠ 0, D.HasGoodReduction K F (D.cast_ne_zero K) hF :=
  sorry

/-- **Theorem 3.11.10** (p. 329): let `A` be an arrangement defined over `ℤ`, viewed over a field
`K` of characteristic zero, with good reduction `L(A) ≅ L(A_q)` over a finite field `F` with `q`
elements. Then `χ_A(q) = #(F^n − ⋃_{H ∈ A_q} H)`. -/
theorem IntArrangement.charPoly_eval_card_eq [CharZero K] (F : Type*) [Field F] [Finite F]
    (hF : ∀ i, (fun j => (D.α i j : F)) ≠ 0) (hD : D.HasGoodReduction K F (D.cast_ne_zero K) hF) :
    (D.toArrangementOfCharZero K).charPoly.eval (Nat.card F : ℤ) =
      ((Set.univ \ ⋃ H ∈ (D.toArrangement F hF).hyperplanes,
        (H : Set (Fin n → F))).ncard : ℤ) :=
  sorry

/-- **Theorem 3.11.10, second form** (p. 329): under the hypotheses of Theorem 3.11.10,
`χ_A(q) = q^n − #⋃_{H ∈ A_q} H`. -/
theorem IntArrangement.charPoly_eval_card_eq_sub [CharZero K] (F : Type*) [Field F] [Finite F]
    (hF : ∀ i, (fun j => (D.α i j : F)) ≠ 0) (hD : D.HasGoodReduction K F (D.cast_ne_zero K) hF) :
    (D.toArrangementOfCharZero K).charPoly.eval (Nat.card F : ℤ) =
      (Nat.card F : ℤ) ^ n -
        ((⋃ H ∈ (D.toArrangement F hF).hyperplanes, (H : Set (Fin n → F))).ncard : ℤ) :=
  sorry

end

section

universe u
open _root_.Module Polynomial Finset
variable (K : Type*) [Field K] [CharZero K]

/-- **Example 3.11.12, rank** (p. 330): `rank(S_n) = n − 1`. -/
theorem rank_shi (n : ℕ) : ((shi n).toArrangementOfCharZero K).rank = n - 1 :=
  sorry

end

section

universe u
open _root_.Module Polynomial Finset

/-- **Theorem 3.11.13** (p. 330): for `n ≥ 1`, the characteristic polynomial of the Shi
arrangement is `χ_{S_n}(x) = x (x − n)^{n−1}` (over any field of characteristic zero). -/
theorem charPoly_shi (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    ((shi n).toArrangementOfCharZero K).charPoly = X * (X - C (n : ℤ)) ^ (n - 1) :=
  sorry

/-- **Corollary 3.11.14, regions** (p. 332): the real Shi arrangement has
`r(S_n) = (n + 1)^{n−1}` regions (also for `n = 0`: one region, and `1 ^ 0 = 1`). -/
theorem numRegions_shi {n : ℕ} :
    ((shi n).toArrangementOfCharZero ℝ).numRegions = (n + 1) ^ (n - 1) :=
  sorry

/-- **Corollary 3.11.14, relatively bounded regions** (p. 332): the real Shi arrangement has
`b(S_n) = (n − 1)^{n−1}` relatively bounded regions (also for `n = 0`, with `0 ^ 0 = 1`). -/
theorem numRelBoundedRegions_shi {n : ℕ} :
    ((shi n).toArrangementOfCharZero ℝ).numRelBoundedRegions = (n - 1) ^ (n - 1) :=
  sorry

end

section

open _root_.Module Polynomial Finset Pointwise
open EnumerativeCombinatorics.Arrangement
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (A : Arrangement K V)

/-- **Proposition 3.11.8** (p. 327): if `A` is an `n`-dimensional arrangement of `m` hyperplanes
in general position, then
`χ_A(x) = xⁿ − m xⁿ⁻¹ + (m choose 2) xⁿ⁻² − ⋯ + (−1)ⁿ (m choose n)`. (Stated over any field.) -/
theorem Arrangement.charPoly_of_inGeneralPosition (hA : A.InGeneralPosition) :
    A.charPoly = ∑ k ∈ range (A.dim + 1),
      C ((-1 : ℤ) ^ k * ((#A.hyperplanes).choose k : ℤ)) * X ^ (A.dim - k) :=
  sorry

end

section

open _root_.Module Polynomial Finset Pointwise
open EnumerativeCombinatorics.Arrangement
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : Arrangement ℝ V)

/-- **Lemma 3.11.6**, first recurrence (p. 326): for a triple `(A, A', A'')` of real
arrangements with distinguished hyperplane `H₀`, `r(A) = r(A') + r(A'')`. -/
theorem Arrangement.numRegions_eq_add {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes) :
    A.numRegions = (A.deletion H₀).numRegions +
      (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).numRegions :=
  sorry

/-- **Lemma 3.11.6**, second recurrence, first case (p. 326): for a triple `(A, A', A'')` of real
arrangements with distinguished hyperplane `H₀`, if `rank(A) = rank(A')` then
`b(A) = b(A') + b(A'')`. -/
theorem Arrangement.numRelBoundedRegions_eq_add {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    (hrank : A.rank = (A.deletion H₀).rank) :
    A.numRelBoundedRegions = (A.deletion H₀).numRelBoundedRegions +
      (A.restrict H₀ (A.nonempty_hyp H₀ h) (A.le_ambient H₀ h)).numRelBoundedRegions :=
  sorry

/-- **Lemma 3.11.6**, second recurrence, second case (p. 326): for a triple `(A, A', A'')` of real
arrangements with distinguished hyperplane `H₀`, if `rank(A) = rank(A') + 1` then `b(A) = 0`. -/
theorem Arrangement.numRelBoundedRegions_eq_zero {H₀ : AffineSubspace ℝ V} (h : H₀ ∈ A.hyperplanes)
    (hrank : A.rank = (A.deletion H₀).rank + 1) :
    A.numRelBoundedRegions = 0 :=
  sorry

/-- **Theorem 3.11.7**, (3.46) (p. 327, Zaslavsky): for an arrangement `A` in an `n`-dimensional
real space, `r(A) = (−1)ⁿ χ_A(−1)`. -/
theorem Arrangement.numRegions_eq : (A.numRegions : ℤ) = (-1) ^ A.dim * A.charPoly.eval (-1) :=
  sorry

/-- **Theorem 3.11.7**, (3.47) (p. 327, Zaslavsky): for a real arrangement `A`,
`b(A) = (−1)^{rank(A)} χ_A(1)`. -/
theorem Arrangement.numRelBoundedRegions_eq :
    (A.numRelBoundedRegions : ℤ) = (-1) ^ A.rank * A.charPoly.eval 1 :=
  sorry

/-- **Proposition 3.11.8** (p. 328): a real `n`-dimensional arrangement of `m` hyperplanes in
general position has `r(A) = 1 + m + (m choose 2) + ⋯ + (m choose n)` regions. -/
theorem Arrangement.numRegions_of_inGeneralPosition (hA : A.InGeneralPosition) :
    A.numRegions = ∑ k ∈ range (A.dim + 1), (#A.hyperplanes).choose k :=
  sorry

/-- **Proposition 3.11.8** (p. 328): a real `n`-dimensional arrangement of `m ≥ 1` hyperplanes in
general position has `b(A) = (−1)ⁿ (1 − m + (m choose 2) − ⋯ + (−1)ⁿ (m choose n))` relatively
bounded regions. (The hypothesis `m ≥ 1` is needed: the empty arrangement in `ℝ¹` has
`b = 1`, while the right-hand side is `−1`.) -/
theorem Arrangement.numRelBoundedRegions_of_inGeneralPosition (hA : A.InGeneralPosition)
    (hm : A.hyperplanes.Nonempty) :
    (A.numRelBoundedRegions : ℤ) =
      (-1) ^ A.dim * ∑ k ∈ range (A.dim + 1), (-1 : ℤ) ^ k * ((#A.hyperplanes).choose k : ℤ) :=
  sorry

/-- **Proposition 3.11.8** (p. 328): a real `n`-dimensional arrangement of `m ≥ 1` hyperplanes in
general position has `b(A) = (m − 1 choose n)` relatively bounded regions. -/
theorem Arrangement.numRelBoundedRegions_eq_choose_of_inGeneralPosition (hA : A.InGeneralPosition)
    (hm : A.hyperplanes.Nonempty) :
    A.numRelBoundedRegions = (#A.hyperplanes - 1).choose A.dim :=
  sorry

end

section

open Finset Polynomial IncidenceAlgebra
variable (α : Type*) [PartialOrder α] [Fintype α]

/-- Proposition 3.12.1(a), (3.51): for `n ≥ 2`, `Z(P, n)` is the number of multichains
`t₁ ≤ ⋯ ≤ t_{n-1}` of `P`. -/
theorem eval_zetaPolynomial [DecidableLE α] (n : ℕ) (hn : 2 ≤ n) :
    (zetaPolynomial α).eval (n : ℚ) = numMultichains α (n - 1) :=
  sorry

/-- Proposition 3.12.1(a): `b_{i+2} = Δ ^ i Z(P, ·)(2)` for `i ≥ 0`, where `Δ` is the forward
difference operator on functions `ℤ → ℚ`. -/
theorem fwdDiff_iter_eval_zetaPolynomial (i : ℕ) :
    (fwdDiff 1)^[i] (fun n : ℤ => (zetaPolynomial α).eval (n : ℚ)) 2 =
      chainCount (⊥ : Hat α) ⊤ (i + 2) :=
  sorry

/-- Proposition 3.12.1(a): the degree of `Z(P, n)` is the length of the longest chain of `P`
(for empty `P` both are `0`). -/
theorem natDegree_zetaPolynomial :
    (zetaPolynomial α).natDegree = posetLength α :=
  sorry

/-- Proposition 3.12.1(a): for `P` of length `d`, the leading coefficient of `Z(P, n)` is
`b_{d+2} / d!` (for empty `P` both are `0`). -/
theorem leadingCoeff_zetaPolynomial :
    (zetaPolynomial α).leadingCoeff =
      (chainCount (⊥ : Hat α) ⊤ (posetLength α + 2) : ℚ) / (posetLength α).factorial :=
  sorry

/-- Proposition 3.12.1(a): `Z(P, 2) = #P`. -/
theorem eval_two_zetaPolynomial : (zetaPolynomial α).eval 2 = Fintype.card α :=
  sorry

/-- Proposition 3.12.1(b): `Z(P, 1) = 1 + μ_{P̂}(0̂, 1̂)`. -/
theorem eval_one_zetaPolynomial [DecidableEq α] :
    (zetaPolynomial α).eval 1 = 1 + (mu ℤ (⊥ : Hat α) ⊤ : ℚ) :=
  sorry

/-- Proposition 3.12.1(b): `Z(P, 1) = χ(Δ(P))`, the (unreduced) Euler characteristic
`χ = χ̃ + 1` of the order complex of `P`. -/
theorem eval_one_zetaPolynomial_eq_reducedEulerChar_add_one [DecidableLE α] :
    (zetaPolynomial α).eval 1 = ((reducedEulerChar (orderComplex α) + 1 : ℤ) : ℚ) :=
  sorry

/-- Proposition 3.12.1(c): if `P` has a `0̂` and a `1̂`, then `Z(P, n) = ζ ^ n (0̂, 1̂)` for every
`n ∈ ℤ` (for `n < 0`, `ζ ^ n = μ ^ (-n)`). -/
theorem eval_zetaPolynomial_eq_zetaUnit_zpow [DecidableEq α] [DecidableLE α] [BoundedOrder α]
    [LocallyFiniteOrder α] (n : ℤ) :
    (zetaPolynomial α).eval (n : ℚ) =
      ((((zetaUnit α ^ n : (IncidenceAlgebra ℤ α)ˣ) : IncidenceAlgebra ℤ α) ⊥ ⊤ : ℤ) : ℚ) :=
  sorry

/-- Proposition 3.12.1(c): if `P` has a `0̂` and a `1̂`, then `Z(P, -1) = μ(0̂, 1̂)`. -/
theorem eval_neg_one_zetaPolynomial [DecidableEq α] [BoundedOrder α] [LocallyFiniteOrder α] :
    (zetaPolynomial α).eval (-1) = (mu ℤ (⊥ : α) ⊤ : ℚ) :=
  sorry

/-- Proposition 3.12.1(c): if `P` has a `0̂` and a `1̂` with `0̂ ≠ 1̂`, then `Z(P, 0) = 0`. -/
theorem eval_zero_zetaPolynomial [BoundedOrder α] (h : (⊥ : α) ≠ ⊤) :
    (zetaPolynomial α).eval 0 = 0 :=
  sorry

/-- Proposition 3.12.1(c): if `P` has a `0̂` and a `1̂`, then `Z(P, 1) = 1`. -/
theorem eval_one_zetaPolynomial_of_boundedOrder [BoundedOrder α] :
    (zetaPolynomial α).eval 1 = 1 :=
  sorry

end

section

open Finset Polynomial IncidenceAlgebra

/-- Example 3.12.2: the zeta polynomial of the boolean algebra `B_d` is `Z(B_d, n) = n ^ d`. -/
theorem zetaPolynomial_finset (d : ℕ) : zetaPolynomial (Finset (Fin d)) = X ^ d :=
  sorry

end

section

open Finset Polynomial IncidenceAlgebra
variable (α : Type*) [PartialOrder α] [Fintype α]

open Classical in
/-- For `P` graded of rank `n` and `S ⊆ [0, n]`, `α_P(S)` is the number of chains of `P` whose
set of ranks is exactly `S`. -/
theorem flagF_eq_card_chains {n : ℕ} (hP : IsGradedOfRank α n) {S : Finset ℕ}
    (hS : S ⊆ range (n + 1)) :
    flagF α S = #{c : Finset α | IsChain (· ≤ ·) (c : Set α) ∧ c.image posetRank = S} :=
  sorry

/-- (3.53): `α_P(S) = ∑_{T ⊆ S} β_P(T)`. -/
theorem flagF_eq_sum_flagH (S : Finset ℕ) :
    (flagF α S : ℤ) = ∑ T ∈ S.powerset, flagH α T :=
  sorry

/-- (3.54): for `P` graded of rank `n` and `S ⊆ [0, n]`, `β_P(S) = (-1) ^ (#S - 1) μ_S(0̂, 1̂)`,
where `μ_S` is the Möbius function of `P̂_S`. The sign is written `-(-1) ^ #S`, which is
`(-1) ^ (#S - 1)` read in `ℤ` (also for `S = ∅`). -/
theorem flagH_eq_neg_one_pow_mul_mu [DecidableEq α] {n : ℕ} (hP : IsGradedOfRank α n) {S : Finset ℕ}
    (hS : S ⊆ range (n + 1)) :
    flagH α S = -(-1) ^ #S * mu ℤ (⊥ : Hat (rankSelected α S)) ⊤ :=
  sorry

/-- The inversion (3.53) determines `β_P`: if `α_P(T) = ∑_{U ⊆ T} γ(U)` for every `T ⊆ S`, then
`γ(S) = β_P(S)`. -/
theorem eq_flagH_of_flagF_eq_sum {S : Finset ℕ} (γ : Finset ℕ → ℤ)
    (h : ∀ T ⊆ S, (flagF α T : ℤ) = ∑ U ∈ T.powerset, γ U) :
    γ S = flagH α S :=
  sorry

end

section

open Finset Polynomial IncidenceAlgebra
variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableLE α]

open Classical in
/-- Theorem 3.13.1: for `L = J(P)` with `#P = n`, a natural labeling `ω` of `P` and
`S ⊆ [n - 1]`, `β_L(S)` is the number of `w ∈ L(P, ω)` with descent set `S`. -/
theorem flagH_lowerSet_eq_card_jordanHolderSet {n : ℕ} (ω : α ≃ Fin n)
    (hω : IsNaturalLabeling ω) {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    flagH (LowerSet α) S =
      #((jordanHolderSet ω).filter fun w : Equiv.Perm (Fin n) => descentSet ⇑w = S) :=
  sorry

end

section

open Finset Polynomial IncidenceAlgebra

/-- Corollary 3.13.2: for `L = B_n` and `S ⊆ [n - 1]`, `β_L(S) = β_n(S)`, the number of
permutations of `[n]` with descent set `S`. -/
theorem flagH_finset_eq_betaDes {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    flagH (Finset (Fin n)) S = betaDes n S :=
  sorry

end

section

open Finset Polynomial IncidenceAlgebra
variable (F : Type*) [Field F] [Fintype F]

open Classical in
/-- Theorem 3.13.3: for `L = B_n(q)`, `q = #F`, and `S ⊆ [n - 1]`,
`β_L(S) = ∑ q ^ inv(w)` over the permutations `w ∈ S_n` with descent set `S`. -/
theorem flagH_submodule_eq_sum {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    flagH (Submodule F (Fin n → F)) S =
      ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => descentSet ⇑w = S),
        (Fintype.card F : ℤ) ^ numInversions ⇑w :=
  sorry

end

section

open Finset
variable {α : Type*} [PartialOrder α]

open Classical in
/-- Theorem 3.14.2: if `P` is graded of rank `n` with an R-labeling `λ` and `S ⊆ [n - 1]`, then
`β_P(S)` is the number of maximal chains `m : 0̂ = t₀ ⋖ t₁ ⋖ ⋯ ⋖ t_n = 1̂` of `P` whose label word
`λ(m) = (λ(t₀, t₁), …, λ(t_{n-1}, t_n))` has descent set `S`. -/
theorem flagH_eq_card_descentSet_labels [Fintype α] [BoundedOrder α] {n : ℕ}
    (hP : IsGradedOfRank α n) (lab : α → α → ℤ) (hlab : IsRLabeling lab) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 (n - 1)) :
    flagH α S = (#{m : Fin (n + 1) → α | m 0 = ⊥ ∧ m (Fin.last n) = ⊤ ∧
      (∀ i : Fin n, m i.castSucc ⋖ m i.succ) ∧
      descentSet (fun i : Fin n => lab (m i.castSucc) (m i.succ)) = S} : ℤ) :=
  sorry

/-- Example 3.14.3: for a natural labeling `ω` of `P`, the labeling `λ(I, I') = ω(t)`,
`I' - I = {t}`, is an R-labeling of `J(P)`. -/
theorem isRLabeling_lowerSetLabel {p : ℕ} {ω : α ≃ Fin p} (hω : IsNaturalLabeling ω) :
    IsRLabeling (lowerSetLabel ω) :=
  sorry

variable (α) in
/-- `J(P)` is an R-poset for every finite poset `P` (Example 3.14.3). -/
theorem isRPoset_lowerSet [Finite α] : IsRPoset (LowerSet α) :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] {p : ℕ}
variable [Fintype α] [DecidableLE α]

/-- Lemma 3.15.3 (the fundamental lemma): `σ` is a `(P,ω)`-partition if and only if
`σ ∈ S_w` for a (necessarily unique) `w ∈ L(P,ω)`. -/
theorem isPOmegaPartition_iff_existsUnique_mem_compatSet (ω : α ≃ Fin p) (σ : α → ℕ) :
    IsPOmegaPartition ω σ ↔ ∃! w, w ∈ jordanHolderSet ω ∧ σ ∈ compatSet ω w :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] {p : ℕ}

/-- Lemma 3.15.4, (3.59):
`F_w = ∏_{j ∈ D(w)} x_{w'_1} ⋯ x_{w'_j} / ∏_{i=1}^p (1 - x_{w'_1} ⋯ x_{w'_i})`, with the
denominator cleared. -/
theorem compatGF_mul_compatDen (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    compatGF ω w * (compatDen ω w : MvPowerSeries α ℤ) = compatNum ω w :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] {p : ℕ}
variable [Fintype α] [DecidableLE α]

/-- Theorem 3.15.5, (3.61): `F_{P,ω} = ∑_{w ∈ L(P,ω)} ∏_{j ∈ D(w)} x_{w'_1} ⋯ x_{w'_j} /
∏_{i=1}^p (1 - x_{w'_1} ⋯ x_{w'_i})` (each denominator is a unit of `MvPowerSeries α ℤ`). -/
theorem pOmegaGF_eq_sum (ω : α ≃ Fin p) :
    pOmegaGF ω = ∑ w ∈ jordanHolderSet ω,
      (compatNum ω w : MvPowerSeries α ℤ) * Ring.inverse (compatDen ω w : MvPowerSeries α ℤ) :=
  sorry

/-- Theorem 3.15.7, (3.63): `G_{P,ω}(x) = W_{P,ω}(x) / ((1 - x)(1 - x²) ⋯ (1 - x^p))`, with the
denominator cleared. -/
theorem pOmegaSeries_mul_prod (ω : α ≃ Fin p) :
    pOmegaSeries ω * ∏ i ∈ range p, (1 - PowerSeries.X ^ (i + 1)) =
      (pOmegaMajPoly ω : PowerSeries ℤ) :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] {p : ℕ}
variable [Fintype α] [DecidableEq α] [DecidableLE α]

/-- Theorem 3.15.8, (3.65): for `p ≥ 1`, `H_{P,ω}(x) = A_{P,ω}(x) / (1 - x)^{p+1}`, with the
denominator cleared. (False for the empty poset, where `H = 1/(1-x)` and `A = x`.) -/
theorem pOmegaOrderSeries_mul_one_sub_X_pow [Nonempty α] (ω : α ≃ Fin p) :
    pOmegaOrderSeries ω * (1 - PowerSeries.X) ^ (p + 1) =
      (pOmegaEulerianPoly ω : PowerSeries ℤ) :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] [Fintype α] {p : ℕ}
variable [DecidableLE α]

/-- Corollary 3.15.13, first part: for a natural labeling, `deg W_P(x) = C(p,2) - δ(P)`. -/
theorem natDegree_pOmegaMajPoly {ω : α ≃ Fin p} (hω : StrictMono ω) :
    (pOmegaMajPoly ω).natDegree = p.choose 2 - totalChainDepth α :=
  sorry

/-- Corollary 3.15.13, second part: for a natural labeling, `W_P(x)` is monic. -/
theorem monic_pOmegaMajPoly {ω : α ≃ Fin p} (hω : StrictMono ω) :
    (pOmegaMajPoly ω).Monic :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] {p : ℕ}

/-- Lemma 3.15.15: `σ ↦ σ + δ` is a bijection from the `P`-partitions onto the strict
`P`-partitions if and only if `P` satisfies the `δ`-chain condition. -/
theorem bijOn_add_chainDepth_iff [Finite α] :
    Set.BijOn (fun σ : α → ℕ => σ + chainDepth) {σ | Antitone σ} {σ | StrictAnti σ} ↔
      DeltaChainCondition α :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] [Fintype α] {p : ℕ}
variable [DecidableEq α]

/-- Lemma 3.15.17(a): `θ_1 : A_1(P) → Ā_{ℓ+1}(P)` is a bijection if and only if `P` satisfies
the `λ`-chain condition. -/
theorem bijOn_orderRevMaps_one_iff :
    Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α 1)
        ↑(strictOrderRevMaps α (posetLength α + 1)) ↔
      LambdaChainCondition α :=
  sorry

/-- Lemma 3.15.17(b): for nonempty `P`, `θ_1` and `θ_2` are both bijections if and only if `P` is
graded. (The empty poset is not graded in the sense of `IsGradedOfRank`, while both maps are
bijections.) -/
theorem bijOn_orderRevMaps_one_two_iff [Nonempty α] :
    (Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α 1)
        ↑(strictOrderRevMaps α (posetLength α + 1)) ∧
      Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α 2)
        ↑(strictOrderRevMaps α (posetLength α + 2))) ↔
      ∃ n, IsGradedOfRank α n :=
  sorry

/-- Lemma 3.15.17(b), last sentence: if `P` is graded, then `θ_i` is a bijection for every
`i ∈ ℙ`. -/
theorem bijOn_orderRevMaps_of_isGradedOfRank {n : ℕ} (h : IsGradedOfRank α n) {i : ℕ}
    (hi : 1 ≤ i) :
    Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α i)
      ↑(strictOrderRevMaps α (posetLength α + i)) :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] [Fintype α] {p : ℕ}

/-- Theorem 3.15.16, (3.71): for a natural labeling, `P` satisfies the `δ`-chain condition if and
only if `x^{C(p,2) - δ(P)} W_P(1/x) = W_P(x)`. -/
theorem deltaChainCondition_iff_reflect [DecidableLE α] {ω : α ≃ Fin p}
    (hω : StrictMono ω) :
    DeltaChainCondition α ↔
      reflect (p.choose 2 - totalChainDepth α) (pOmegaMajPoly ω) = pOmegaMajPoly ω :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] [Fintype α] {p : ℕ}
variable [DecidableEq α] [DecidableLE α]

/-- Corollary 3.15.18, first claim: `Ω_P(-1) = Ω_P(-2) = ⋯ = Ω_P(-ℓ) = 0`. -/
theorem orderPolynomial_eval_neg_eq_zero {m : ℕ} (hm : m ∈ Icc 1 (posetLength α)) :
    (orderPolynomial α).eval (-(m : ℚ)) = 0 :=
  sorry

/-- Corollary 3.15.18(a): `P` satisfies the `λ`-chain condition if and only if
`Ω_P(-ℓ-1) = (-1)^p`. -/
theorem lambdaChainCondition_iff_orderPolynomial_eval :
    LambdaChainCondition α ↔
      (orderPolynomial α).eval (-(posetLength α : ℚ) - 1) = (-1) ^ Fintype.card α :=
  sorry

/-- Corollary 3.15.18(b): for nonempty `P`, the following are equivalent: (i) `P` is graded;
(ii) `Ω_P(-ℓ-1) = (-1)^p` and `Ω_P(-ℓ-2) = (-1)^p Ω_P(2)`; (iii) `Ω_P(-ℓ-m) = (-1)^p Ω_P(m)` for
all `m ∈ ℤ`. (For the empty poset (ii) and (iii) hold but it is not graded in the sense of
`IsGradedOfRank`.) -/
theorem tfae_isGradedOfRank_orderPolynomial [Nonempty α] :
    List.TFAE
      [∃ n, IsGradedOfRank α n,
        (orderPolynomial α).eval (-(posetLength α : ℚ) - 1) = (-1) ^ Fintype.card α ∧
          (orderPolynomial α).eval (-(posetLength α : ℚ) - 2) =
            (-1) ^ Fintype.card α * (orderPolynomial α).eval 2,
        ∀ m : ℤ, (orderPolynomial α).eval (-(posetLength α : ℚ) - m) =
          (-1) ^ Fintype.card α * (orderPolynomial α).eval (m : ℚ)] :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] {p : ℕ}

/-- `F_w` is a rational function: it has the presentation of Lemma 3.15.4. -/
theorem exists_isPresentation_compatGF (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    ∃ N D, IsPresentation (compatGF ω w) N D :=
  sorry

/-- `F_{P,ω}` is a rational function: it has a presentation (from Theorem 3.15.5). -/
theorem exists_isPresentation_pOmegaGF (ω : α ≃ Fin p) :
    ∃ N D, IsPresentation (pOmegaGF ω) N D :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] {p : ℕ}
variable [Fintype α]

/-- Lemma 3.15.9: as rational functions,
`x_1 x_2 ⋯ x_p F_{w̄}(x_1, …, x_p) = (-1)^p F_w(1/x_1, …, 1/x_p)`, where `F_{w̄}` is taken with
respect to the complementary labeling `ω̄`. -/
theorem prod_X_mul_compatGF_compl (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p))
    {N D N' D' : MvPolynomial α ℤ} (h : IsPresentation (compatGF ω w) N D)
    (h' : IsPresentation (compatGF (complLabeling ω) (complPerm w)) N' D') :
    algebraMap _ (MvRatFunc α) (∏ t : α, MvPolynomial.X (R := ℤ) t) *
        (algebraMap _ (MvRatFunc α) N' / algebraMap _ (MvRatFunc α) D') =
      (-1) ^ p * (invVars N / invVars D) :=
  sorry

/-- Theorem 3.15.10 (the reciprocity theorem for `(P,ω)`-partitions): as rational functions,
`x_1 x_2 ⋯ x_p F_{P,ω̄}(x_1, …, x_p) = (-1)^p F_{P,ω}(1/x_1, …, 1/x_p)`. -/
theorem prod_X_mul_pOmegaGF_compl (ω : α ≃ Fin p) {N D N' D' : MvPolynomial α ℤ}
    (h : IsPresentation (pOmegaGF ω) N D) (h' : IsPresentation (pOmegaGF (complLabeling ω)) N' D') :
    algebraMap _ (MvRatFunc α) (∏ t : α, MvPolynomial.X (R := ℤ) t) *
        (algebraMap _ (MvRatFunc α) N' / algebraMap _ (MvRatFunc α) D') =
      (-1) ^ p * (invVars N / invVars D) :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] {p : ℕ}

/-- Lemma 3.15.11, (3.68): if `f` is a polynomial over a field `K` of characteristic `0` with
`deg f ≤ p`, then `H(x) = ∑_{m ≥ 0} f(m) x^m = P(x) / (1 - x)^{p+1}` for a polynomial `P` with
`deg P ≤ p` (the denominator cleared). -/
theorem exists_mk_eval_mul_one_sub_X_pow {K : Type*} [Field K] [CharZero K] (f : K[X])
    (hf : f.natDegree ≤ p) :
    ∃ P : K[X], P.natDegree ≤ p ∧
      PowerSeries.mk (fun m => f.eval (m : K)) * (1 - PowerSeries.X) ^ (p + 1) =
        (P : PowerSeries K) :=
  sorry

/-- Lemma 3.15.11, (3.69): as rational functions `∑_{m ≥ 1} f(-m) x^m = -H(1/x)`; with
`H = P / (1 - x)^{p+1}` as in (3.68), `-H(1/x) = (-1)^p x · x^p P(1/x) / (1 - x)^{p+1}`, and the
statement is given with the denominator cleared. -/
theorem mk_eval_neg_mul_one_sub_X_pow {K : Type*} [Field K] [CharZero K] (f : K[X])
    (hf : f.natDegree ≤ p) (P : K[X])
    (hP : PowerSeries.mk (fun m => f.eval (m : K)) * (1 - PowerSeries.X) ^ (p + 1) =
      (P : PowerSeries K)) :
    PowerSeries.mk (fun m => if m = 0 then 0 else f.eval (-(m : K))) *
        (1 - PowerSeries.X) ^ (p + 1) =
      (((-1) ^ p * X * reflect p P : K[X]) : PowerSeries K) :=
  sorry

end

section

open Finset Polynomial
variable {α : Type*} [PartialOrder α] {p : ℕ}
variable [Fintype α] [DecidableEq α]

/-- Corollary 3.15.12 (the reciprocity theorem for order polynomials):
`Ω_{P,ω̄}(m) = (-1)^p Ω_{P,ω}(-m)`, as polynomials. -/
theorem pOmegaOrderPoly_complLabeling (ω : α ≃ Fin p) :
    pOmegaOrderPoly (complLabeling ω) = (-1) ^ p * (pOmegaOrderPoly ω).comp (-X) :=
  sorry

end

section

open Finset Polynomial IncidenceAlgebra
variable {α : Type*} [PartialOrder α] [Fintype α]

/-- **Proposition 3.16.1.** If `P` is Eulerian of rank `n`, then `Z(P,-m) = (-1)^n Z(P,m)`;
as polynomials, `Z(P,-X) = (-1)^n Z(P,X)`. -/
theorem zetaPolynomial_comp_neg_X [DecidableEq α] [LocallyFiniteOrder α] [BoundedOrder α] {n : ℕ}
    (hP : IsEulerian α) (hn : IsGradedOfRank α n) :
    (zetaPolynomial α).comp (-X) = (-1) ^ n * zetaPolynomial α :=
  sorry

/-- **Proposition 3.16.2.** If the finite poset `P` with `0̂` is simplicial, then
`Z(P,m) = ∑_{i ≥ 0} W_i (m-1)^i` with `W_i = #{t ∈ P : [0̂,t] ≅ B_i}`, as polynomials. -/
theorem zetaPolynomial_eq_sum_numBooleanBelow [OrderBot α] (hP : IsSimplicial α) :
    zetaPolynomial α =
      ∑ i ∈ range (Fintype.card α + 1), (numBooleanBelow α i : ℚ[X]) * (X - 1) ^ i :=
  sorry

/-- **Proposition 3.16.2**, "in particular". If the finite poset `P` with `0̂` is simplicial,
then `Z(P,q+1)` is the rank-generating function `∑_{t ∈ P} q^{ρ(t)}` of `P`. The book also
assumes `P` graded; with `ρ(t)` the height of `t` (which is `i` when `[0̂,t] ≅ B_i`) this is not
needed. -/
theorem zetaPolynomial_comp_X_add_one [OrderBot α] (hP : IsSimplicial α) :
    (zetaPolynomial α).comp (X + 1) = rankGenFun ℚ α :=
  sorry

end

section

open Finset Polynomial IncidenceAlgebra
variable {α : Type*} [PartialOrder α] [DecidableEq α] [LocallyFiniteOrder α]
  [BoundedOrder α]

/-- **Lemma 3.16.3.** Let `P` be a finite poset with `0̂` and `1̂`, and `t ∈ P - {0̂, 1̂}`. Then
`μ_{P-t}(0̂,1̂) = μ_P(0̂,1̂) - μ_P(0̂,t) μ_P(t,1̂)`. -/
theorem mu_ne_eq_sub (t : α) (h0 : t ≠ ⊥) (h1 : t ≠ ⊤) :
    mu ℤ (⟨⊥, h0.symm⟩ : {x : α // x ≠ t}) ⟨⊤, h1.symm⟩ =
      mu ℤ (⊥ : α) ⊤ - mu ℤ (⊥ : α) t * mu ℤ t (⊤ : α) :=
  sorry

end

section

open Finset Polynomial IncidenceAlgebra
variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [LocallyFiniteOrder α]
  [BoundedOrder α]

open Classical in
/-- **Lemma 3.16.4.** Let `P` be a finite poset with `0̂ ≠ 1̂`, and `Q` a subposet containing
`0̂` and `1̂`. Then `μ_Q(0̂,1̂) = ∑ (-1)^k μ_P(0̂,t_1) μ_P(t_1,t_2) ⋯ μ_P(t_k,1̂)`, summed over the
chains `0̂ < t_1 < ⋯ < t_k < 1̂` of `P` with every `t_i ∉ Q` (the chain `0̂ < 1̂` contributes
`μ_P(0̂,1̂)`). A chain is `c : Fin (k + 2) → α`, strictly monotone, from `⊥` to `⊤`; `k` runs up
to `#P`, beyond which there are no chains. The hypothesis `0̂ ≠ 1̂` (implicit in the book) is
needed: for a one-point `P` the left side is `1` and there is no chain. -/
theorem mu_subposet_eq_sum_chains (hbt : (⊥ : α) ≠ ⊤) (Q : Finset α) (hb : ⊥ ∈ Q) (ht : ⊤ ∈ Q) :
    mu ℤ (⟨⊥, hb⟩ : Q) ⟨⊤, ht⟩ =
      ∑ k ∈ range (Fintype.card α),
        ∑ c ∈ {c : Fin (k + 2) → α | StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last (k + 1)) = ⊤ ∧
            ∀ i : Fin k, c i.succ.castSucc ∉ Q},
          (-1) ^ k * ∏ i : Fin (k + 1), mu ℤ (c i.castSucc) (c i.succ) :=
  sorry

/-- **Proposition 3.16.5.** Let `P` be Eulerian of rank `n`, `Q` a subposet of `P` containing
`0̂` and `1̂`, and `Q̄ = (P - Q) ∪ {0̂, 1̂}`. Then `μ_Q(0̂,1̂) = (-1)^{n-1} μ_{Q̄}(0̂,1̂)`. The
exponent is `n - 1` in `ℕ`, so for `n = 0` (`P = Q = Q̄` a point) both sides are `1`; the book's
`(-1)^{-1} = -1` would be false there. -/
theorem mu_subposet_eq_neg_one_pow_mul_mu_compl {n : ℕ} (hP : IsEulerian α)
    (hn : IsGradedOfRank α n) (Q : Finset α) (hb : ⊥ ∈ Q) (ht : ⊤ ∈ Q) :
    mu ℤ (⟨⊥, hb⟩ : Q) ⟨⊤, ht⟩ =
      (-1) ^ (n - 1) *
        mu ℤ (⟨⊥, mem_union_right _ (mem_insert_self _ _)⟩ : ↥((univ \ Q) ∪ {⊥, ⊤}))
          ⟨⊤, mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))⟩ :=
  sorry

/-- **Corollary 3.16.6.** Let `P` be Eulerian of rank `n`, `S ⊆ [n-1]` and
`S̄ = [n-1] - S`. Then `β_P(S) = β_P(S̄)`. -/
theorem flagH_sdiff_eq {n : ℕ} (hP : IsEulerian α) (hn : IsGradedOfRank α n) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 (n - 1)) :
    flagH α (Icc 1 (n - 1) \ S) = flagH α S :=
  sorry

end

section

open Finset Polynomial IncidenceAlgebra
variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [LocallyFiniteOrder α]

/-- **Theorem 3.16.9.** If `P` is Eulerian of rank `n + 1`, then its toric `h`-polynomial
satisfies `f(P,x) = x^n f(P,1/x)`; equivalently, writing `f(P,x) = ∑_{i=0}^n h_i x^{n-i}`,
`h_i = h_{n-i}`. -/
theorem toricF_top_reflect [BoundedOrder α] {n : ℕ} (hP : IsEulerian α)
    (hn : IsGradedOfRank α (n + 1)) :
    (toricF α ⊤).reflect n = toricF α ⊤ :=
  sorry

end

section

open Finset
variable (α : Type*) [PartialOrder α] [Fintype α] [BoundedOrder α]

/-- Theorem 3.17.1 (p. 359): if `P` is an Eulerian poset, there is a polynomial `Φ_P(c,d)` in
the noncommuting variables `c, d` (with integer coefficients) such that
`Ψ_P(a,b) = Φ_P(a + b, ab + ba)`. -/
theorem exists_cdSubst_eq_posetABIndex [LocallyFiniteOrder α] [DecidableEq α] (hP : IsEulerian α) :
    ∃ Φ : FreeAlgebra ℤ CDLetter, cdSubst Φ = posetABIndex α :=
  sorry

end

section

open Finset

/-- Theorem 3.17.2, first part: for `n ≥ 1`, `dim 𝓕_n = F_n`. -/
theorem finrank_flagHSpan (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (flagHSpan n) = Nat.fib n :=
  sorry

/-- Theorem 3.17.2, second part: for `n ≥ 1`, `dim 𝓖_n = F_n - 1`. -/
theorem finrank_direction_flagHAffineSpan (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (flagHAffineSpan n).direction = Nat.fib n - 1 :=
  sorry

end

section

open Finset PowerSeries
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α] {B : ℕ → ℕ}

/-- In a binomial poset, lengths of intervals are additive: `ℓ(s,u) + ℓ(u,t) = ℓ(s,t)` for
`s ≤ u ≤ t`. -/
theorem IsBinomialPoset.intervalLength_add (hP : IsBinomialPoset α B) {s u t : α}
    (hsu : s ≤ u) (hut : u ≤ t) :
    intervalLength s u + intervalLength u t = intervalLength s t :=
  sorry

/-- A binomial poset has an `n`-interval `[0̂,t]` for every `n`. -/
theorem IsBinomialPoset.exists_intervalLength_bot_eq (hP : IsBinomialPoset α B) (n : ℕ) :
    ∃ t : α, intervalLength ⊥ t = n :=
  sorry

/-- The factorial function of a binomial poset satisfies `B(0) = B(1) = 1`. -/
theorem IsBinomialPoset.factorial_zero_and_one (hP : IsBinomialPoset α B) :
    B 0 = 1 ∧ B 1 = 1 :=
  sorry

/-- The factorial function of a binomial poset is positive. -/
theorem IsBinomialPoset.factorial_pos (hP : IsBinomialPoset α B) (n : ℕ) : 0 < B n :=
  sorry

/-- (3.89): in an `n`-interval `[s,t]` of a binomial poset, the number `(n i)_P` of elements `u`
with `ℓ(s,u) = i` satisfies `(n i)_P · B(i) · B(n - i) = B(n)`. -/
theorem IsBinomialPoset.card_filter_intervalLength_mul (hP : IsBinomialPoset α B) {s t : α}
    (hst : s ≤ t) {i : ℕ} (hi : i ≤ intervalLength s t) :
    #{u ∈ Icc s t | intervalLength s u = i} * (B i * B (intervalLength s t - i)) =
      B (intervalLength s t) :=
  sorry

/-- The factorial function of a binomial poset satisfies `B(k)ⁿ ∣ B(kn)`. -/
theorem IsBinomialPoset.pow_dvd_factorial_mul (hP : IsBinomialPoset α B) (k n : ℕ) :
    B k ^ n ∣ B (k * n) :=
  sorry

/-- Example 3.18.3(f): for `k ≥ 1`, the Veronese subposet `P^(k)` of a binomial poset is
binomial, with factorial function `B_k(n) = B(kn) / B(k)ⁿ`. -/
theorem IsBinomialPoset.veronese (hP : IsBinomialPoset α B) {k : ℕ} (hk : 0 < k) :
    IsBinomialPoset (Veronese α k) fun n => B (k * n) / B k ^ n :=
  sorry

end

section

open Finset PowerSeries
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α] {B : ℕ → ℕ}
variable (K : Type*) [Field K]

/-- Theorem 3.18.4, first clause: for a binomial poset, the reduced incidence functions form a
subalgebra of `I(P)`, i.e. the subalgebra they generate consists of them alone. -/
theorem IsBinomialPoset.coe_reducedIncidenceAlgebra [DecidableEq α]
    (hP : IsBinomialPoset α B) :
    ((reducedIncidenceAlgebra K α : Subalgebra K (IncidenceAlgebra K α)) :
      Set (IncidenceAlgebra K α)) = {f | IsReducedIncidence K f} :=
  sorry

/-- Theorem 3.18.4, second clause: over a field of characteristic `0`, `φ(f) = ∑ f(n) xⁿ/B(n)`
is a `K`-algebra isomorphism `R(P) ≃ K⟦x⟧`. -/
theorem IsBinomialPoset.exists_algEquiv_powerSeries [DecidableEq α] [CharZero K]
    (hP : IsBinomialPoset α B) :
    ∃ φ : reducedIncidenceAlgebra K α ≃ₐ[K] K⟦X⟧, ∀ (f : reducedIncidenceAlgebra K α) (s t : α),
      s ≤ t → coeff (intervalLength s t) (φ f) =
        (f : IncidenceAlgebra K α) s t / B (intervalLength s t) :=
  sorry

/-- Proposition 3.18.5: the inverse in `I(P)` of an invertible reduced incidence function of a
binomial poset is a reduced incidence function. -/
theorem IsBinomialPoset.isReducedIncidence_inv [DecidableEq α] (hP : IsBinomialPoset α B)
    {f : IncidenceAlgebra K α} (hf : IsReducedIncidence K f) (hu : IsUnit f) :
    IsReducedIncidence K (↑hu.unit⁻¹ : IncidenceAlgebra K α) :=
  sorry

end

section

open Finset PowerSeries
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] {B : ℕ → ℕ}
variable (K : Type*) [Field K]

/-- Example 3.18.6, first sentence: the zeta function is a reduced incidence function. -/
theorem isReducedIncidence_zeta [DecidableLE α] :
    IsReducedIncidence K (IncidenceAlgebra.zeta K : IncidenceAlgebra K α) :=
  sorry

end

section

open Finset PowerSeries
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α] {B : ℕ → ℕ}
variable (K : Type*) [Field K]

/-- Example 3.18.7, (3.91): over a field of characteristic `0`, the Möbius function of a binomial
poset satisfies `∑ μ(n) xⁿ/B(n) = (∑ xⁿ/B(n))⁻¹`, i.e.
`μ(s,t) = B(ℓ(s,t)) · [x^{ℓ(s,t)}] (∑ xⁿ/B(n))⁻¹`. -/
theorem IsBinomialPoset.mu_eq_mul_coeff_inv [DecidableEq α] [CharZero K]
    (hP : IsBinomialPoset α B) {s t : α} (hst : s ≤ t) :
    IncidenceAlgebra.mu K s t =
      (B (intervalLength s t) : K) * coeff (intervalLength s t) (factorialSeries K B)⁻¹ :=
  sorry

end

section

open Finset PowerSeries
open EnumerativeCombinatorics.FinDimSubspace
variable {F : Type*} [Field F]

/-- Every interval `[s,t]` of `B(q)` is isomorphic to the lattice of subspaces of `Fⁿ`,
`n = ℓ(s,t)`. -/
theorem FinDimSubspace.nonempty_orderIso_Icc {s t : FinDimSubspace F} (hst : s ≤ t) :
    Nonempty (Set.Icc s t ≃o Submodule F (Fin (intervalLength s t) → F)) :=
  sorry

/-- Example 3.18.3(c): for a finite field `F` with `q` elements, `B(q)` is a binomial poset with
factorial function `B(n) = (n)!` evaluated at `q`. -/
theorem FinDimSubspace.isBinomialPoset [Fintype F] :
    IsBinomialPoset (FinDimSubspace F) fun n => (qFactorial ℕ n).eval (Fintype.card F) :=
  sorry

end

section

open Finset PowerSeries
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α] {B : ℕ → ℕ}
variable {K : Type*} [Field K] [CharZero K]

open Classical in
/-- Lemma 3.19.1, (3.94):
`-∑_{n ≥ 1} μ_S(n) xⁿ/B(n) = (∑_{n ≥ 1} xⁿ/B(n)) (1 + ∑_{n ∈ S} μ_S(n) xⁿ/B(n))`,
with `m n` playing `μ_S(n)` (a term `n = 0 ∈ S` is not counted in the last sum). -/
theorem neg_mk_rankSelectedMu_eq_mul (hP : IsBinomialPoset α B) (S : Set ℕ) (m : ℕ → K)
    (hm : ∀ s t : α, s ≤ t → rankSelectedMu K S s t = m (intervalLength s t)) :
    -(mk fun n => if n = 0 then 0 else m n / B n) =
      (mk fun n => if n = 0 then 0 else ((B n : K))⁻¹) *
        (1 + mk fun n => if 0 < n ∧ n ∈ S then m n / B n else 0) :=
  sorry

/-- Lemma 3.19.2, (3.95): for `S = kℙ`,
`1 + ∑_{n ∈ S} μ_S(n) xⁿ/B(n) = (∑_{n ≥ 0} x^{kn}/B(kn))⁻¹`. -/
theorem one_add_mk_rankSelectedMu_eq_inv (hP : IsBinomialPoset α B) {k : ℕ} (hk : 0 < k)
    (m : ℕ → K)
    (hm : ∀ s t : α, s ≤ t →
      rankSelectedMu K {j | ∃ n, 0 < n ∧ j = k * n} s t = m (intervalLength s t)) :
    1 + (mk fun n => if 0 < n ∧ k ∣ n then m n / B n else 0) =
      (mk fun n => if k ∣ n then ((B n : K))⁻¹ else 0)⁻¹ :=
  sorry

/-- Corollary 3.19.3: for `S = kℙ`,
`-∑_{n ≥ 1} μ_S(n) xⁿ/B(n) = (∑_{n ≥ 1} xⁿ/B(n)) (∑_{n ≥ 0} x^{kn}/B(kn))⁻¹`. -/
theorem neg_mk_rankSelectedMu_eq_mul_inv (hP : IsBinomialPoset α B) {k : ℕ} (hk : 0 < k)
    (m : ℕ → K)
    (hm : ∀ s t : α, s ≤ t →
      rankSelectedMu K {j | ∃ n, 0 < n ∧ j = k * n} s t = m (intervalLength s t)) :
    -(mk fun n => if n = 0 then 0 else m n / B n) =
      (mk fun n => if n = 0 then 0 else ((B n : K))⁻¹) *
        (mk fun n => if k ∣ n then ((B n : K))⁻¹ else 0)⁻¹ :=
  sorry

end

section

open Finset PowerSeries
variable (F : Type*) [Field F] [Fintype F]

/-- Proposition 3.19.4, (3.97), at `q = #F`:
`∑_{n ≥ 1} (-1)^{⌊(n-1)/k⌋} f_{n,k}(q) xⁿ/(n)! =
(∑_{n ≥ 1} xⁿ/(n)!) (∑_{n ≥ 0} x^{kn}/(kn)!)⁻¹`. -/
theorem mk_periodicDescentInvPoly_eq_mul_inv {k : ℕ} (hk : 0 < k) :
    (mk fun n => if n = 0 then 0 else
        (-1) ^ ((n - 1) / k) *
          Polynomial.aeval (Fintype.card F : ℚ) (periodicDescentInvPoly n k) /
            (qFactorial ℚ n).eval (Fintype.card F : ℚ)) =
      (mk fun n => if n = 0 then 0 else ((qFactorial ℚ n).eval (Fintype.card F : ℚ))⁻¹) *
        (mk fun n => if k ∣ n then ((qFactorial ℚ n).eval (Fintype.card F : ℚ))⁻¹ else 0)⁻¹ :=
  sorry

end

section

variable {H : Type*} [Group H] {τ : ℕ → H}

/-- Lemma 3.20.2(a): `γ_j² = 1`. -/
theorem prod_gammaWord_sq (hτ : IsTauFamily τ) (j : ℕ) :
    ((gammaWord j).map τ).prod ^ 2 = 1 :=
  sorry

/-- Lemma 3.20.2(a), second equality: `(γ*_j)² = 1`. -/
theorem prod_gammaStarWord_sq (hτ : IsTauFamily τ) (j : ℕ) :
    ((gammaStarWord j).map τ).prod ^ 2 = 1 :=
  sorry

/-- Lemma 3.20.2(c): `δ_j γ_j = γ_j δ_j⁻¹`. -/
theorem prod_deltaWord_mul_prod_gammaWord (hτ : IsTauFamily τ) (j : ℕ) :
    ((deltaWord j).map τ).prod * ((gammaWord j).map τ).prod =
      ((gammaWord j).map τ).prod * (((deltaWord j).map τ).prod)⁻¹ :=
  sorry

/-- Lemma 3.20.2(b): `δ_j^{j+1} = γ_j γ*_j`. -/
theorem prod_deltaWord_pow (hτ : IsTauFamily τ) (j : ℕ) :
    ((deltaWord j).map τ).prod ^ (j + 1) =
      ((gammaWord j).map τ).prod * ((gammaStarWord j).map τ).prod :=
  sorry

end

section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

/-- Theorem 3.20.1(a): evacuation is an involution, `ε² = 1`. -/
theorem evacuation_evacuation_labelFn {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    evacuation (evacuation (labelFn f)) = labelFn f :=
  sorry

/-- Theorem 3.20.1(b): `∂^p = εε*`, that is `f∂^p = (fε)ε*`. -/
theorem promotion_iterate_card_labelFn {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    promotion^[Fintype.card α] (labelFn f) = dualEvacuation (evacuation (labelFn f)) :=
  sorry

/-- Theorem 3.20.1(c): `∂ε = ε∂⁻¹`, in the form `f∂ε∂ = fε`. -/
theorem promotion_evacuation_promotion_labelFn {f : α ≃ Fin (Fintype.card α)}
    (hf : f ∈ linearExtensions α) :
    promotion (evacuation (promotion (labelFn f))) = evacuation (labelFn f) :=
  sorry

end

section

/-- Example 3.21.2(1): if `P` is `r`-differential and `Q` is `s`-differential, then `P × Q` is
`(r + s)`-differential. -/
theorem IsDifferential.prod {α β : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α]
    [PartialOrder β] [OrderBot β] [LocallyFiniteOrder β] [DecidableLE (α × β)] {r s : ℕ}
    (hP : IsDifferential α r) (hQ : IsDifferential β s) : IsDifferential (α × β) (r + s) :=
  sorry

/-- Example 3.21.2(2): Young's lattice `Y` is `1`-differential. -/
theorem isDifferential_youngDiagram : IsDifferential YoungDiagram 1 :=
  sorry

end

section

open PowerSeries

open Finset in
/-- Proposition 3.21.3: a locally finite graded poset with `0̂` is `r`-differential if and only
if `DU - UD = rI`. (Either side forces every element to have finitely many upper covers.) -/
theorem isDifferential_iff_downOp_mul_upOp_sub {K : Type*} [Field K] [CharZero K]
    {α : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α] (r : ℕ) (hr : 0 < r)
    (hgr : IsGraded α) :
    IsDifferential α r ↔
      downOp K α * upOp K α - upOp K α * downOp K α = (r : Module.End K (α → K)) :=
  sorry

end

section

open PowerSeries
variable {K : Type*} [CommRing K] {α : Type*} [PartialOrder α]
variable [OrderBot α] [LocallyFiniteOrder α]

/-- Proposition 3.21.4: in an `r`-differential poset, `DP̄ = (U + r)P̄`, where `P̄ = 1`. -/
theorem IsDifferential.downOp_one {r : ℕ} (h : IsDifferential α r) :
    downOp K α 1 = upOp K α 1 + (r : K) • (1 : α → K) :=
  sorry

/-- Example 3.21.5(a): the coefficient of `t` in `U^{ρ(t)} 0̂` is `e(t)`, the number of saturated
chains from `0̂` to `t`. -/
theorem upOp_pow_single_bot_apply [DecidableEq α] (t : α) :
    ((upOp K α) ^ posetRank t) (Pi.single ⊥ 1) t = (numSatChains α t : K) :=
  sorry

/-- Example 3.21.5(c): in an `r`-differential poset, `∑_{t ∈ P_n} e(t)² = ⟨DⁿUⁿ 0̂, 0̂⟩`. -/
theorem IsDifferential.finsum_numSatChains_sq [DecidableEq α] {r : ℕ} (h : IsDifferential α r)
    (n : ℕ) :
    ∑ᶠ t ∈ rankLevel α n, ((numSatChains α t : K) ^ 2) =
      ((downOp K α) ^ n) (((upOp K α) ^ n) (Pi.single ⊥ 1)) ⊥ :=
  sorry

end

section

open PowerSeries
variable {A : Type*} [Ring A] [Algebra ℚ A] (U D : A) (r : ℚ)

/-- Theorem 3.21.6(a), equation (3.105): if `DU - UD = r`, then
`e^{(U+D)x} = e^{rx²/2} e^{Ux} e^{Dx}`. -/
theorem expSeries_add_of_commutator (h : D * U - U * D = algebraMap ℚ A r) :
    expSeries (U + D) =
      PowerSeries.map (algebraMap ℚ A)
          ((PowerSeries.exp ℚ).subst ((r / 2) • PowerSeries.X ^ 2 : PowerSeries ℚ)) *
        expSeries U * expSeries D :=
  sorry

/-- Theorem 3.21.6(b), for a polynomial: if `DU - UD = r`, then `e^{Dx} g(U) = g(U + rx) e^{Dx}`.
The book's statement for `f(U) = ∑ₙ gₙ(U) yⁿ` follows coefficientwise in `y`. -/
theorem expSeries_mul_C_aeval_of_commutator (h : D * U - U * D = algebraMap ℚ A r)
    (g : Polynomial ℚ) :
    expSeries D * PowerSeries.C (Polynomial.aeval U g) =
      Polynomial.aeval (PowerSeries.C U + (algebraMap ℚ A r) • PowerSeries.X) g *
        expSeries D :=
  sorry

/-- Theorem 3.21.6(c), equation (3.106): if `DU - UD = r`, then
`e^{Dx} e^{Ux} = e^{rx²} e^{Ux} e^{Dx}`. -/
theorem expSeries_mul_expSeries_of_commutator (h : D * U - U * D = algebraMap ℚ A r) :
    expSeries D * expSeries U =
      PowerSeries.map (algebraMap ℚ A)
          ((PowerSeries.exp ℚ).subst (r • PowerSeries.X ^ 2 : PowerSeries ℚ)) *
        expSeries U * expSeries D :=
  sorry

end

section

variable {α : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α] {r : ℕ}

/-- Theorem 3.21.12: the adjacency matrix of the Hasse diagram `P_{j-1,j}` of an
`r`-differential poset has eigenvalue `0` with multiplicity `p_j - p_{j-1}` and eigenvalues
`±√(rs)` with multiplicity `p_{j-s} - p_{j-s-1}` for `1 ≤ s ≤ j` (with `p_{-1} = 0`). Stated as
the characteristic polynomial: the matrix is real symmetric, so algebraic and geometric
multiplicities agree, and `±√(rs)` are the roots of `X² - rs`. -/
theorem IsDifferential.charpoly_adjMatrix_twoLevelHasse (h : IsDifferential α r) (j : ℕ)
    (hj : 1 ≤ j) [Fintype ↥(rankLevel α (j - 1) ∪ rankLevel α j)] [DecidableEq α]
    [DecidableRel (twoLevelHasse α j).Adj] :
    ((twoLevelHasse α j).adjMatrix ℂ).charpoly =
      Polynomial.X ^ ((rankLevel α j).ncard - (rankLevel α (j - 1)).ncard) *
        ∏ s ∈ Finset.Icc 1 j, (Polynomial.X ^ 2 - Polynomial.C ((r * s : ℕ) : ℂ)) ^
          ((rankLevel α (j - s)).ncard -
            if s = j then 0 else (rankLevel α (j - s - 1)).ncard) :=
  sorry

/-- Corollary 3.21.13: for `m > 0`, the number of closed walks of length `2m` in `P_{j-1,j}`
starting (and ending) at an element of `P_j` is `∑_{s=1}^j (p_{j-s} - p_{j-s-1}) (rs)^m`, with
`p_{-1} = 0`. (In the proof on p. 390 the book misprints the size `p_{j-1} + p_j` of
`P_{j-1,j}` as `p_{s-1} + p_s`.) -/
theorem IsDifferential.card_closedWalks_twoLevelHasse (h : IsDifferential α r) (j : ℕ)
    (hj : 1 ≤ j) {m : ℕ} (hm : 0 < m) :
    ∑ᶠ (t : ↥(rankLevel α (j - 1) ∪ rankLevel α j)) (_ : posetRank t.1 = j),
        Nat.card {w : (twoLevelHasse α j).Walk t t // w.length = 2 * m} =
      ∑ s ∈ Finset.Icc 1 j,
        ((rankLevel α (j - s)).ncard - if s = j then 0 else (rankLevel α (j - s - 1)).ncard) *
          (r * s) ^ m :=
  sorry

end

section

open PowerSeries
variable {α : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α] {r : ℕ}

/-- Theorem 3.21.7 (odd case): in an `r`-differential poset, `κ_ℓ = 0` for odd `ℓ`. -/
theorem IsDifferential.numClosedHasseWalks_of_odd (h : IsDifferential α r) {ℓ : ℕ}
    (hℓ : Odd ℓ) : numClosedHasseWalks α ℓ = 0 :=
  sorry

/-- Theorem 3.21.7: in an `r`-differential poset, `κ_{2n} = (2n - 1)!! rⁿ`. -/
theorem IsDifferential.numClosedHasseWalks_two_mul (h : IsDifferential α r) (n : ℕ) :
    numClosedHasseWalks α (2 * n) = (2 * n - 1).doubleFactorial * r ^ n :=
  sorry

/-- Theorem 3.21.8: in an `r`-differential poset, `∑_{t ∈ P_n} e(t)² = rⁿ n!`. -/
theorem IsDifferential.finsum_numSatChains_sq_eq (h : IsDifferential α r) (n : ℕ) :
    ∑ᶠ t ∈ rankLevel α n, numSatChains α t ^ 2 = r ^ n * n.factorial :=
  sorry

/-- Theorem 3.21.9, (3.107): `e^{Dx} P̄ = e^{rx + rx²/2 + Ux} P̄`. -/
theorem IsDifferential.seriesAction_expSeries_downOp (h : IsDifferential α r) :
    seriesAction (expSeries (downOp ℚ α)) 1 =
      seriesAction (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ)))
          ((exp ℚ).subst ((r : ℚ) • X + ((r : ℚ) / 2) • X ^ 2)) *
        expSeries (upOp ℚ α)) 1 :=
  sorry

/-- Theorem 3.21.9, (3.108): `e^{(U + D)x} P̄ = e^{rx + rx² + 2Ux} P̄`. -/
theorem IsDifferential.seriesAction_expSeries_upOp_add_downOp (h : IsDifferential α r) :
    seriesAction (expSeries (upOp ℚ α + downOp ℚ α)) 1 =
      seriesAction (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ)))
          ((exp ℚ).subst ((r : ℚ) • X + (r : ℚ) • X ^ 2)) *
        expSeries (2 • upOp ℚ α)) 1 :=
  sorry

/-- Theorem 3.21.9, (3.109): `e^{Dx} e^{Ux} P̄ = e^{rx + 3rx²/2 + 2Ux} P̄`. -/
theorem IsDifferential.seriesAction_expSeries_downOp_mul_upOp (h : IsDifferential α r) :
    seriesAction (expSeries (downOp ℚ α) * expSeries (upOp ℚ α)) 1 =
      seriesAction (PowerSeries.map (algebraMap ℚ (Module.End ℚ (α → ℚ)))
          ((exp ℚ).subst ((r : ℚ) • X + (3 * (r : ℚ) / 2) • X ^ 2)) *
        expSeries (2 • upOp ℚ α)) 1 :=
  sorry

/-- Theorem 3.21.10: `∑ₙ α(0 → n) xⁿ / n! = e^{rx + rx²/2}`. -/
theorem IsDifferential.egf_alphaZero (h : IsDifferential α r) :
    PowerSeries.mk (fun n => (alphaZero α n : ℚ) / n.factorial) =
      (exp ℚ).subst ((r : ℚ) • X + ((r : ℚ) / 2) • X ^ 2) :=
  sorry

/-- Theorem 3.21.10: `∑ₙ δₙ xⁿ / n! = e^{rx + rx²}`. -/
theorem IsDifferential.egf_numHasseWalksFromBot (h : IsDifferential α r) :
    PowerSeries.mk (fun n => (numHasseWalksFromBot α n : ℚ) / n.factorial) =
      (exp ℚ).subst ((r : ℚ) • X + (r : ℚ) • X ^ 2) :=
  sorry

/-- Theorem 3.21.11: `∑_{n, k} α(n → n + k) qⁿ xᵏ / k! = F(P, q) exp(rx / (1 - q) +
rx² / (2 (1 - q²)))`, as a series in `x` with coefficients in `ℚ⟦q⟧`. -/
theorem IsDifferential.upChainCount_genFun (h : IsDifferential α r) :
    PowerSeries.mk (fun k => PowerSeries.mk (fun n => (upChainCount α n k : ℚ) / k.factorial)) =
      PowerSeries.C (rankGenSeries ℚ α) *
        (exp (PowerSeries ℚ)).subst
          (PowerSeries.C ((r : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹) * PowerSeries.X +
            PowerSeries.C ((r : PowerSeries ℚ) * (2 * (1 - PowerSeries.X ^ 2))⁻¹) *
              PowerSeries.X ^ 2) :=
  sorry

end

section

variable {α : Type*} [PartialOrder α]

/-- **Definition 3.14.1**: an edge labeling `λ` is an R-labeling iff every interval `[s, t]` has a
unique saturated chain `s = t₀ ⋖ t₁ ⋖ ⋯ ⋖ t_ℓ = t` with weakly increasing labels. -/
theorem isRLabeling_iff (lab : α → α → ℤ) :
    IsRLabeling lab ↔ ∀ s t : α, s ≤ t → ∃! l : List α, l.head? = some s ∧
      l.getLast? = some t ∧ l.IsChain (· ⋖ ·) ∧ (labelWord lab l).IsChain (· ≤ ·) :=
  sorry

/-- **Definition 3.15.1**: `σ : P → ℕ` is a `(P,ω)`-partition iff `s ≤ t ⇒ σ(s) ≥ σ(t)`, and
`s < t`, `ω(s) > ω(t) ⇒ σ(s) > σ(t)`. -/
theorem isPOmegaPartition_iff {p : ℕ} (ω : α ≃ Fin p) (σ : α → ℕ) :
    IsPOmegaPartition ω σ ↔ Antitone σ ∧ ∀ s t, s < t → ω t < ω s → σ t < σ s :=
  sorry

end

/-- **Definition 3.9.1**: the Möbius algebra `A(L, K)` is the monoid algebra over `K` of the
monoid `(L, ⊓, ⊤)`. -/
theorem moebiusAlgebra_def (L K : Type*) [Lattice L] [OrderTop L] [CommRing K] :
    MoebiusAlgebra L K = MonoidAlgebra K (MeetMonoid L) :=
  sorry

/-- **Definition 3.18.2**: `P` is a binomial poset with factorial function `B` iff it contains an
infinite chain, every interval `[s,t]` is graded of rank `ℓ(s,t)`, and every interval of length
`n` has exactly `B(n)` maximal chains. -/
theorem isBinomialPoset_iff (α : Type*) [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α]
    (B : ℕ → ℕ) :
    IsBinomialPoset α B ↔ (∃ C : Set α, IsChain (· ≤ ·) C ∧ C.Infinite) ∧
      (∀ s t : α, s ≤ t → IsGradedOfRank (Set.Icc s t) (intervalLength s t)) ∧
        ∀ s t : α, s ≤ t → numMaxChains (Set.Icc s t) = B (intervalLength s t) :=
  sorry

/-- **Definition 3.21.1**: `P` is `r`-differential iff `r > 0`, `P` is graded, every `t` is
covered by exactly `r` more elements than it covers, and any two distinct elements cover as many
elements as cover both of them. -/
theorem isDifferential_iff (α : Type*) [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α]
    (r : ℕ) :
    IsDifferential α r ↔ 0 < r ∧ IsGraded α ∧
      (∀ t : α, {u | t ⋖ u}.encard = {s | s ⋖ t}.encard + r) ∧
        ∀ s t : α, s ≠ t → {u | u ⋖ s ∧ u ⋖ t}.encard = {u | s ⋖ u ∧ t ⋖ u}.encard :=
  sorry

section

open Finset Polynomial
variable {R : Type*} [CommRing R]

/-- `∑ f(n) xⁿ = P(x)/Q(x)` for a polynomial `P` with `deg P < deg Q` (cleared:
`(∑ f(n) xⁿ) Q = P`) if and only if `f` satisfies the recurrence (4.2) of `Q`; the equivalence
(i) ⇔ (ii) of Theorem 4.1.1, for any polynomial `Q` over any commutative ring (p. 536). -/
theorem exists_degree_lt_mk_mul_eq_iff_satisfiesRecurrence (Q : R[X]) (f : ℕ → R) :
    (∃ P : R[X], P.degree < Q.natDegree ∧ PowerSeries.mk f * (Q : PowerSeries R) = P) ↔
      SatisfiesRecurrence Q f :=
  sorry

end

section

open Finset Polynomial
variable {K : Type*} [Field K] [CharZero K]

/-- Uniqueness of the polynomials in (4.3) (p. 536): if `γ₁, …, γ_k` are distinct and nonzero
and `∑ᵢ Pᵢ(n) γᵢⁿ = ∑ᵢ P'ᵢ(n) γᵢⁿ` for all sufficiently large `n ∈ ℕ`, then `Pᵢ = P'ᵢ` for every
`i`. -/
theorem eq_of_eventually_expPolySum_eq {k : ℕ} {γ : Fin k → K} (hγ : Function.Injective γ)
    (hγ0 : ∀ i, γ i ≠ 0) {P P' : Fin k → K[X]}
    (h : ∃ N : ℕ, ∀ n ≥ N, expPolySum P γ n = expPolySum P' γ n) : P = P' :=
  sorry

/-- Theorem 4.1.1: let `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}` with `γ₁, …, γ_k` distinct and nonzero,
`mᵢ ≥ 1`, `Q(0) = 1` and `d = deg Q ≥ 1`. For `f : ℕ → K` the following are equivalent:
(i) `∑ f(n) xⁿ = P(x)/Q(x)` for a polynomial `P` with `deg P < d`;
(ii) `f` satisfies the linear recurrence (4.2) of `Q`;
(iii) `f(n) = ∑ᵢ Pᵢ(n) γᵢⁿ` for all `n ≥ 0`, for polynomials `Pᵢ` with `deg Pᵢ < mᵢ`. -/
theorem tfae_mk_mul_eq_satisfiesRecurrence_expPolySum (Q : K[X]) (hQ0 : Q.coeff 0 = 1)
    (hd : 1 ≤ Q.natDegree) {k : ℕ} (γ : Fin k → K) (m : Fin k → ℕ)
    (hγ : Function.Injective γ) (hγ0 : ∀ i, γ i ≠ 0) (hm : ∀ i, 1 ≤ m i)
    (hQ : Q = ∏ i, (1 - C (γ i) * X) ^ m i) (f : ℕ → K) :
    List.TFAE
      [∃ P : K[X], P.degree < Q.natDegree ∧ PowerSeries.mk f * (Q : PowerSeries K) = P,
        SatisfiesRecurrence Q f,
        ∃ P : Fin k → K[X], (∀ i, (P i).degree < m i) ∧ ∀ n : ℕ, f n = expPolySum P γ n] :=
  sorry

end

section

open Finset Polynomial
variable {K : Type*} [Field K] [CharZero K]

/-- Corollary 4.2.1. Let `Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}` with the `γᵢ` distinct and nonzero, `mᵢ ≥ 1`,
`Q(0) = 1` and `d = deg Q ≥ 1`, and let `f : ℕ → K` satisfy `(∑ f(n) xⁿ) Q(x) = P(x)` with
`deg P < d` and `f(n) = ∑ᵢ Pᵢ(n) γᵢⁿ` with `deg Pᵢ < mᵢ` for all `n`. The following are
equivalent: (i) `P` and `Q` are coprime; (ii) there are no `0 ≤ c < d` and `β₁, …, β_c` with
`f(n + c) + β₁ f(n + c - 1) + ⋯ + β_c f(n) = 0` for all `n ≥ 0`; (iii) `deg Pᵢ = mᵢ - 1` for
every `i`. -/
theorem tfae_isCoprime_not_exists_shorter_recurrence_degree_eq (Q : K[X]) (hQ0 : Q.coeff 0 = 1)
    (hd : 1 ≤ Q.natDegree) {k : ℕ} (γ : Fin k → K) (m : Fin k → ℕ) (hγ : Function.Injective γ)
    (hγ0 : ∀ i, γ i ≠ 0) (hm : ∀ i, 1 ≤ m i) (hQ : Q = ∏ i, (1 - C (γ i) * X) ^ m i)
    (f : ℕ → K) (P : K[X]) (hP : P.degree < Q.natDegree)
    (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K)) (Pi : Fin k → K[X])
    (hPi : ∀ i, (Pi i).degree < m i) (hf : ∀ n : ℕ, f n = ∑ i, (Pi i).eval (n : K) * γ i ^ n) :
    List.TFAE [IsCoprime P Q,
      ¬ ∃ c < Q.natDegree, ∃ β : ℕ → K,
        ∀ n : ℕ, f (n + c) + ∑ i ∈ Icc 1 c, β i * f (n + c - i) = 0,
      ∀ i, (Pi i).degree = ((m i - 1 : ℕ) : WithBot ℕ)] :=
  sorry

/-- The hypotheses of Corollary 4.2.1 can all hold at once: `Q = 1 - x` (`k = 1`, `γ₁ = 1`,
`m₁ = 1`), `f = 1`, `P = 1` and `P₁ = 1`. -/
theorem exists_hypotheses_tfae_isCoprime_not_exists_shorter_recurrence :
    ∃ (Q : K[X]) (γ : Fin 1 → K) (m : Fin 1 → ℕ) (f : ℕ → K) (P : K[X]) (Pi : Fin 1 → K[X]),
      Q.coeff 0 = 1 ∧ 1 ≤ Q.natDegree ∧ Function.Injective γ ∧ (∀ i, γ i ≠ 0) ∧
      (∀ i, 1 ≤ m i) ∧ Q = ∏ i, (1 - C (γ i) * X) ^ m i ∧ P.degree < Q.natDegree ∧
      PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K) ∧
      (∀ i, (Pi i).degree < m i) ∧ ∀ n : ℕ, f n = ∑ i, (Pi i).eval (n : K) * γ i ^ n :=
  sorry

end

section

open Finset Polynomial
variable {K : Type*} [Field K]

/-- **Proposition 4.2.2** (main claim). Let `∑ f(n) xⁿ = P(x)/Q(x)` with `Q(0) ≠ 0`. A finitely
supported `f₁ : ℕ →₀ K` (the pair of the finite set `E_f` and the nonzero values of `f₁` on it)
has `∑ (f + f₁)(n) xⁿ = R(x)/Q(x)` for some polynomial `R` with `deg R < deg Q` if and only if
`f₁` is the exceptional correction of `P/Q`; so such an `f₁` exists and is unique. -/
theorem exists_degree_lt_mk_add_mul_iff_eq_exceptionalCorrection {P Q : K[X]} {f : ℕ → K}
    (hQ : Q.coeff 0 ≠ 0) (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K))
    (f₁ : ℕ →₀ K) :
    (∃ R : K[X], R.degree < Q.degree ∧
        PowerSeries.mk (f + ⇑f₁) * (Q : PowerSeries K) = (R : PowerSeries K)) ↔
      f₁ = exceptionalCorrection P Q :=
  sorry

/-- **Proposition 4.2.2(i)**. If the exceptional set `E_f` of `P/Q` is nonempty, then
`m(f) = max E_f = deg P - deg Q`. -/
theorem max'_support_exceptionalCorrection {P Q : K[X]} (hQ : Q ≠ 0)
    (hE : (exceptionalCorrection P Q).support.Nonempty) :
    (exceptionalCorrection P Q).support.max' hE = P.natDegree - Q.natDegree :=
  sorry

/-- **Proposition 4.2.2(ii)**. Let `∑ f(n) xⁿ = P(x)/Q(x)` with `Q(0) ≠ 0` and `d = deg Q`. If
the exceptional set `E_f` is nonempty, then `m(f) = max E_f` is the largest `n ∈ ℕ` at which the
recurrence (4.2), `Q₀ f(n + d) + Q₁ f(n + d - 1) + ⋯ + Q_d f(n) = 0`, fails. -/
theorem isGreatest_not_recurrence_max'_support_exceptionalCorrection {P Q : K[X]} {f : ℕ → K}
    (hQ : Q.coeff 0 ≠ 0) (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K))
    (hE : (exceptionalCorrection P Q).support.Nonempty) :
    IsGreatest
      {n : ℕ | ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) ≠ 0}
      ((exceptionalCorrection P Q).support.max' hE) :=
  sorry

/-- **Proposition 4.2.2(iii)**. Let `K` have characteristic `0`, let
`Q = ∏ᵢ (1 - γᵢ x)^{mᵢ}` with the `γᵢ` distinct and nonzero and `mᵢ ≥ 1`, and let
`∑ f(n) xⁿ = P(x)/Q(x)` with nonempty exceptional set `E_f`. Then there is a family of
polynomials `P₁, …, P_k` which is the only one for which (4.3), `f(n) = ∑ᵢ Pᵢ(n) γᵢⁿ`, holds for
all `n` sufficiently large, and `m(f) = max E_f` is the largest `n ∈ ℕ` at which (4.3) fails for
this family. -/
theorem existsUnique_expPolySum_isGreatest_ne_max'_support_exceptionalCorrection [CharZero K]
    {P Q : K[X]} {k : ℕ} (γ : Fin k → K) (m : Fin k → ℕ) (hγ : Function.Injective γ)
    (hγ0 : ∀ i, γ i ≠ 0) (hm : ∀ i, 1 ≤ m i) (hQ : Q = ∏ i, (1 - C (γ i) * X) ^ m i)
    {f : ℕ → K} (hF : PowerSeries.mk f * (Q : PowerSeries K) = (P : PowerSeries K))
    (hE : (exceptionalCorrection P Q).support.Nonempty) :
    ∃ Pi : Fin k → K[X],
      (∀ Pi' : Fin k → K[X],
          (∃ N : ℕ, ∀ n ≥ N, f n = expPolySum Pi' γ n) ↔ Pi' = Pi) ∧
        IsGreatest {n : ℕ | f n ≠ expPolySum Pi γ n}
          ((exceptionalCorrection P Q).support.max' hE) :=
  sorry

end

section

open Finset Polynomial

/-- Proposition 4.2.3: let `Q ∈ K[x]` with `Q(0) ≠ 0` and let `f : ℤ → K` satisfy the
recurrence (4.2) of `Q` for all `n ∈ ℤ`. Then `F(x) = ∑_{n ≥ 0} f(n) xⁿ` is the expansion of a
rational function `r ∈ K(x)`, and `F̄(x) = ∑_{n ≥ 1} f(-n) xⁿ` is the expansion of the rational
function `-r(1/x)`; that is, `F̄(x) = -F(1/x)` as rational functions. -/
theorem exists_isExpansion_mk_and_isExpansion_negSeries_neg_ratFuncInvX {K : Type*} [Field K]
    {Q : K[X]} (hQ0 : Q.coeff 0 ≠ 0) {f : ℤ → K} (hf : SatisfiesRecurrenceInt Q f) :
    ∃ r : RatFunc K, IsExpansion (PowerSeries.mk fun n : ℕ => f n) r ∧
      IsExpansion (negSeries f) (-ratFuncInvX r) :=
  sorry

end

section

open Finset Polynomial
variable {K : Type*} [Field K] {P Q : K[X]} {f : ℤ → K}

/-- Corollary 4.2.4(i). Let `f : ℤ → K` be nonzero and satisfy the recurrence (4.2) of `Q` on
`ℤ`, where `Q(0) = 1`, and let `∑_{n ≥ 0} f(n) xⁿ · Q(x) = P(x)`. Then the least `n ∈ ℕ` with
`f(n) ≠ 0` is `r`, the least `j` with `[xʲ] P ≠ 0` (the trailing degree of `P`), and
`f(r) = [x^r] P`. -/
theorem isLeast_apply_ne_zero_natTrailingDegree (hQ0 : Q.coeff 0 = 1)
    (hf : SatisfiesRecurrenceInt Q f)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K))
    (hf0 : f ≠ 0) :
    IsLeast {n : ℕ | f n ≠ 0} P.natTrailingDegree ∧
      f P.natTrailingDegree = P.coeff P.natTrailingDegree :=
  sorry

/-- Corollary 4.2.4(ii), with the misprint `β_s` corrected to `β_{d-s}`. Let `f : ℤ → K` be
nonzero and satisfy the recurrence (4.2) of `Q` on `ℤ`, where `Q(0) = 1`, `d = deg Q`, and let
`∑_{n ≥ 0} f(n) xⁿ · Q(x) = P(x)`. Then `s = deg Q - deg P` is the least `n ≥ 1` with
`f(-n) ≠ 0`, it is also the least `j ≥ 1` with `[x^{d-j}] P ≠ 0`, and
`f(-s) = -α_d⁻¹ β_{d-s}`, where `α_d` is the leading coefficient of `Q` and
`β_{d-s} = [x^{d-s}] P` is the leading coefficient of `P`. -/
theorem isLeast_apply_neg_ne_zero_natDegree_sub (hQ0 : Q.coeff 0 = 1)
    (hf : SatisfiesRecurrenceInt Q f)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K))
    (hf0 : f ≠ 0) :
    IsLeast {n : ℕ | 1 ≤ n ∧ f (-(n : ℤ)) ≠ 0} (Q.natDegree - P.natDegree) ∧
      IsLeast {j : ℕ | 1 ≤ j ∧ P.coeff (Q.natDegree - j) ≠ 0} (Q.natDegree - P.natDegree) ∧
      f (-((Q.natDegree - P.natDegree : ℕ) : ℤ)) =
        -(Q.leadingCoeff)⁻¹ * P.coeff (Q.natDegree - (Q.natDegree - P.natDegree)) :=
  sorry

/-- Corollary 4.2.4(iii). Let `f : ℤ → K` satisfy the recurrence (4.2) of `Q` on `ℤ`, where
`Q(0) = 1`, let `∑_{n ≥ 0} f(n) xⁿ · Q(x) = P(x)`, and let `F = P/Q ∈ K(x)`,
`r = min {j : [xʲ] P ≠ 0}` and `s = deg Q - deg P`. For `ε ∈ {1, -1}`,
`F(x) = ε x^{r-s} F(1/x)` as rational functions if and only if `f(n) = -ε f(-n + r - s)` for all
`n ∈ ℤ`. -/
theorem algebraMap_div_eq_mul_zpow_mul_ratFuncInvX_iff (hQ0 : Q.coeff 0 = 1)
    (hf : SatisfiesRecurrenceInt Q f)
    (hF : PowerSeries.mk (fun n : ℕ => f n) * (Q : PowerSeries K) = (P : PowerSeries K))
    (ε : K) (hε : ε = 1 ∨ ε = -1) :
    algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q =
        algebraMap K (RatFunc K) ε *
          RatFunc.X ^ ((P.natTrailingDegree : ℤ) - (Q.natDegree - P.natDegree : ℕ)) *
          ratFuncInvX (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) ↔
      ∀ n : ℤ, f n = -ε * f (-n + P.natTrailingDegree - (Q.natDegree - P.natDegree : ℕ)) :=
  sorry

end

section

open Finset Polynomial
variable {K : Type*} [Field K]

/-- Rational power series are closed under linear combinations: if `F` and `G` are rational, then
so is `αF + βG` for all scalars `α, β` (p. 542). -/
theorem IsRationalSeries.smul_add_smul {F G : PowerSeries K} (hF : IsRationalSeries F)
    (hG : IsRationalSeries G) (α β : K) : IsRationalSeries (α • F + β • G) :=
  sorry

/-- Rational power series are closed under products: if `F` and `G` are rational, then so is
`FG` (p. 542). -/
theorem IsRationalSeries.mul {F G : PowerSeries K} (hF : IsRationalSeries F)
    (hG : IsRationalSeries G) : IsRationalSeries (F * G) :=
  sorry

/-- Rational power series are closed under exact quotients: if `F` and `G ≠ 0` are rational and
`F = GH` for a power series `H` (that is, `F/G ∈ K[[x]]`), then `H = F/G` is rational
(p. 542). -/
theorem IsRationalSeries.of_eq_mul {F G H : PowerSeries K} (hF : IsRationalSeries F)
    (hG : IsRationalSeries G) (hG0 : G ≠ 0) (h : F = G * H) : IsRationalSeries H :=
  sorry

end

section

open Finset Polynomial

/-- Proposition 4.2.5. If `F` and `G` are rational power series over a field `K`, then so is
their Hadamard product `F ∗ G = ∑ f(n) g(n) xⁿ` (p. 542; the book takes `K = ℂ`). -/
theorem IsRationalSeries.hadamardProd {K : Type*} [Field K] {F G : PowerSeries K}
    (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (EnumerativeCombinatorics.hadamardProd F G) :=
  sorry

end

section

open Finset Polynomial
variable {K : Type*}
variable [Field K] [CharZero K]

/-- Corollary 4.3.1: for `f : ℕ → K` and `d ∈ ℕ` the following are equivalent:
(i) `∑_{n ≥ 0} f(n) xⁿ = P(x)/(1 - x)^{d+1}` for a polynomial `P` with `deg P ≤ d` (cleared:
`(∑ f(n) xⁿ)(1 - x)^{d+1} = P`);
(ii) `∑_{i=0}^{d+1} (-1)^{d+1-i} C(d+1, i) f(n + i) = 0` for all `n ∈ ℕ`;
(iii) `f` is a polynomial function of degree at most `d`: `f(n) = p(n)` for all `n ∈ ℕ`, for a
polynomial `p` with `deg p ≤ d` (p. 543). -/
theorem tfae_mk_mul_one_sub_X_pow_sum_choose_shift_polynomial (f : ℕ → K) (d : ℕ) :
    List.TFAE
      [∃ P : K[X], P.degree ≤ d ∧
          PowerSeries.mk f * (1 - PowerSeries.X) ^ (d + 1) = (P : PowerSeries K),
        ∀ n : ℕ, ∑ i ∈ range (d + 2),
          (-1 : K) ^ (d + 1 - i) * ((d + 1).choose i : K) * f (n + i) = 0,
        ∃ p : K[X], p.degree ≤ d ∧ ∀ n : ℕ, f n = p.eval (n : K)] :=
  sorry

/-- Corollary 4.3.1 (Moreover): if `(∑ f(n) xⁿ)(1 - x)^{d+1} = P` with `deg P ≤ d`, and
`f(n) = p(n)` for all `n ∈ ℕ` with `deg p ≤ d`, then `f` has degree exactly `d` (`deg p = d`) if
and only if `P(1) ≠ 0` (p. 543). -/
theorem degree_eq_iff_eval_one_ne_zero_of_mk_mul_one_sub_X_pow {f : ℕ → K} {d : ℕ} {P p : K[X]}
    (hPd : P.degree ≤ d)
    (hP : PowerSeries.mk f * (1 - PowerSeries.X) ^ (d + 1) = (P : PowerSeries K))
    (hpd : p.degree ≤ d) (hp : ∀ n : ℕ, f n = p.eval (n : K)) :
    p.degree = d ↔ P.eval 1 ≠ 0 :=
  sorry

end

section

open Finset Polynomial
variable {K : Type*}

/-- Over a field of characteristic zero, for `N > 0`, `f` is a quasipolynomial of quasiperiod `N`
and degree at most `d` if and only if `∑ f(n) xⁿ = P(x)/(1 - x^N)^{d+1}` for a polynomial `P`
with `deg P < N(d + 1)`, written with the denominator cleared (p. 546, the route of
Proposition 4.4.1). -/
theorem isQuasipolynomialDegLE_iff_exists_mk_mul_one_sub_X_pow_pow [Field K] [CharZero K]
    {N : ℕ} (hN : 0 < N) (d : ℕ) (f : ℕ → K) :
    IsQuasipolynomialDegLE N d f ↔
      ∃ P : K[X], P.degree < ↑(N * (d + 1)) ∧
        PowerSeries.mk f * (((1 - X ^ N) ^ (d + 1) : K[X]) : PowerSeries K) = P :=
  sorry

/-- Proposition 4.4.1 (i) ⇔ (ii) ⇔ (iii): for `f : ℕ → ℂ` and `N > 0`, (i) `f` is a
quasipolynomial of quasiperiod `N`; (ii) `∑ f(n) xⁿ = P(x)/Q(x)` with `Q(0) ≠ 0`, `deg P < deg Q`
and every zero `α` of `Q` satisfying `α^N = 1` (denominator cleared, not necessarily in lowest
terms); (iii) `f(n) = ∑_γ P_γ(n) γⁿ` for all `n ≥ 0`, the sum over the distinct `N`-th roots of
unity `γ`, for polynomials `P_γ`. -/
theorem tfae_isQuasipolynomial_mk_mul_eq_sum_nthRoots {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    List.TFAE
      [IsQuasipolynomial N f,
        ∃ P Q : ℂ[X], Q.coeff 0 ≠ 0 ∧ P.degree < Q.degree ∧ (∀ α : ℂ, Q.IsRoot α → α ^ N = 1) ∧
          PowerSeries.mk f * (Q : PowerSeries ℂ) = P,
        ∃ P : ℂ → ℂ[X], ∀ n : ℕ,
          f n = ∑ γ ∈ nthRootsFinset N (1 : ℂ), (P γ).eval (n : ℂ) * γ ^ n] :=
  sorry

/-- Proposition 4.4.1, "Moreover". Let `N > 0` and `f : ℕ → ℂ` with `∑ f(n) xⁿ = P(x)/Q(x)`,
where `P` and `Q` are coprime, `deg P < deg Q` and every zero of `Q` is an `N`-th root of unity,
and let `f(n) = ∑_γ R_γ(n) γⁿ` for all `n ≥ 0`, the sum over the distinct `N`-th roots of unity.
Then for every `N`-th root of unity `γ`, the multiplicity of `γ⁻¹` as a root of `Q` is
`deg R_γ + 1` if `R_γ ≠ 0`, and `0` if `R_γ = 0`. -/
theorem rootMultiplicity_inv_eq_ite_of_isCoprime_of_quasipolynomial {N : ℕ} (hN : 0 < N)
    {f : ℕ → ℂ} {P Q : ℂ[X]} (hPQ : IsCoprime P Q) (hdeg : P.degree < Q.degree)
    (hroots : ∀ α : ℂ, Q.IsRoot α → α ^ N = 1) (hF : PowerSeries.mk f * (Q : PowerSeries ℂ) = P)
    {R : ℂ → ℂ[X]}
    (hR : ∀ n : ℕ, f n = ∑ γ ∈ nthRootsFinset N (1 : ℂ), (R γ).eval (n : ℂ) * γ ^ n)
    {γ : ℂ} (hγ : γ ∈ nthRootsFinset N (1 : ℂ)) :
    Q.rootMultiplicity γ⁻¹ = if R γ = 0 then 0 else (R γ).natDegree + 1 :=
  sorry

/-- Over a field of characteristic zero, a quasipolynomial `f : ℕ → K` of quasiperiod `N` has a
unique extension `F : ℤ → K` that is a quasipolynomial of quasiperiod `N` on `ℤ`
(p. 546, "or `f : ℤ → ℂ`"; used for Theorem 4.6.9). -/
theorem IsQuasipolynomial.existsUnique_isQuasipolynomialInt [Field K] [CharZero K] {N : ℕ}
    {f : ℕ → K} (hf : IsQuasipolynomial N f) :
    ∃! F : ℤ → K, IsQuasipolynomialInt N F ∧ ∀ n : ℕ, F n = f n :=
  sorry

end

section

variable {ι κ : Type*} [Fintype ι]

/-- Slack variables (pp. 548-549): `(α, γ) ↦ α` is a bijection from the `ℕ`-solutions of
`Φα = 0`, `Ψα - γ = 0` onto the `ℕ`-solutions of `Φα = 0`, `Ψα ≥ 0`. -/
theorem bijOn_solMonoid_slackMatrix {μ : Type*} [Fintype μ] [DecidableEq μ]
    (Φ : Matrix κ ι ℤ) (Ψ : Matrix μ ι ℤ) :
    Set.BijOn (fun β : ι ⊕ μ → ℕ => β ∘ Sum.inl) (solMonoid (slackMatrix Φ Ψ))
      (ineqSolSet Φ Ψ) :=
  sorry

/-- The solution cone `C` is pointed (p. 551). -/
theorem salient_solCone (Φ : Matrix κ ι ℤ) :
    (solCone Φ : ConvexCone ℚ (ι → ℚ)).Salient :=
  sorry

/-- The solution cone `C` is a convex polyhedral cone, an intersection of finitely many linear
half-spaces (p. 551). -/
theorem dualFG_solCone (Φ : Matrix κ ι ℤ) :
    (solCone Φ).DualFG (LinearMap.id : Module.Dual ℚ (ι → ℚ) →ₗ[ℚ] Module.Dual ℚ (ι → ℚ)) :=
  sorry

end

section

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **Lemma 4.5.1.** A pointed convex polyhedral cone `C` has a triangulation `Γ` whose
`1`-dimensional faces are the extreme rays of `C` (p. 550). -/
theorem exists_isTriangulation {C : PointedCone 𝕜 V}
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hs : (C : ConvexCone 𝕜 V).Salient) :
    ∃ Γ : Finset (PointedCone 𝕜 V), IsTriangulation C Γ ∧
      ∀ R : PointedCone 𝕜 V, (R ∈ Γ ∧ coneDim R = 1) ↔ IsExtremeRay C R :=
  sorry

end

section

open IncidenceAlgebra Pointwise
variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V] [FiniteDimensional 𝕜 V] {C : PointedCone 𝕜 V} {Γ : Finset (PointedCone 𝕜 V)}

/-- **Lemma 4.5.2**, first part. For a triangulation `Γ` of a pointed polyhedral cone `C`, the
poset `Γ̂` is graded of rank `d + 1`, where `d = dim C` (p. 551). -/
theorem isGradedOfRank_triangHat
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hs : (C : ConvexCone 𝕜 V).Salient) (hΓ : IsTriangulation C Γ) :
    IsGradedOfRank (TriangHat Γ) (coneDim C + 1) :=
  sorry

/-- **Lemma 4.5.2**, `μ(σ, τ) = (-1)^{dim τ - dim σ}` for `σ ≤ τ < 1̂` in `Γ̂` (p. 551). -/
theorem mu_triangHat_of_le
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hs : (C : ConvexCone 𝕜 V).Salient) (hΓ : IsTriangulation C Γ) {σ τ : {σ // σ ∈ Γ}}
    (hστ : σ.1 ≤ τ.1) :
    mu ℤ (TriangHat.of σ) (TriangHat.of τ) = (-1) ^ (coneDim τ.1 - coneDim σ.1) :=
  sorry

/-- **Lemma 4.5.2**, `μ(σ, 1̂) = (-1)^{d - dim σ + 1}` for `σ ∈ Γ°` (p. 551). -/
theorem mu_triangHat_top_of_mem_triangInterior
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hs : (C : ConvexCone 𝕜 V).Salient) (hΓ : IsTriangulation C Γ) {σ : {σ // σ ∈ Γ}}
    (hσ : σ.1 ∈ triangInterior C Γ) :
    mu ℤ (TriangHat.of σ) ⊤ = (-1) ^ (coneDim C - coneDim σ.1 + 1) :=
  sorry

/-- **Lemma 4.5.2**, `μ(σ, 1̂) = 0` for `σ ∈ ∂Γ` (p. 551). -/
theorem mu_triangHat_top_of_mem_triangBoundary
    (hC : C.DualFG (LinearMap.id : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual 𝕜 V))
    (hs : (C : ConvexCone 𝕜 V).Salient) (hΓ : IsTriangulation C Γ) {σ : {σ // σ ∈ Γ}}
    (hσ : σ.1 ∈ triangBoundary C Γ) :
    mu ℤ (TriangHat.of σ) ⊤ = 0 :=
  sorry

end

section

open IncidenceAlgebra Pointwise
variable {ι κ : Type*} [Fintype ι] {Φ : Matrix κ ι ℤ}
  {Γ : Finset (PointedCone ℚ (ι → ℚ))}

/-- The solution cone `C` of `Φα = 0` has a triangulation (by Lemma 4.5.1, one whose `1`-faces
are the extreme rays of `C`). -/
theorem exists_isTriangulation_solCone (Φ : Matrix κ ι ℤ) :
    ∃ Γ : Finset (PointedCone ℚ (ι → ℚ)), IsTriangulation (solCone Φ) Γ ∧
      ∀ R : PointedCone ℚ (ι → ℚ), (R ∈ Γ ∧ coneDim R = 1) ↔ IsExtremeRay (solCone Φ) R :=
  sorry

/-- For a triangulation `Γ` of `C`, `E = ⋃_{σ ∈ Γ} E_σ` (p. 551). -/
theorem solMonoid_eq_biUnion_latticePts (hΓ : IsTriangulation (solCone Φ) Γ) :
    (solMonoid Φ : Set (ι → ℕ)) = ⋃ σ ∈ Γ, latticePts σ :=
  sorry

/-- For a triangulation `Γ` of `C`, `E` is the disjoint union of the sets `Ē_σ`, `σ ∈ Γ`
(p. 552; the book prints `Ē` for `E`). -/
theorem solMonoid_eq_biUnion_latticePtsOpen (hΓ : IsTriangulation (solCone Φ) Γ) :
    (solMonoid Φ : Set (ι → ℕ)) = (⋃ σ ∈ Γ, latticePtsOpen Γ σ) ∧
      (Γ : Set (PointedCone ℚ (ι → ℚ))).PairwiseDisjoint (latticePtsOpen Γ) :=
  sorry

/-- **Lemma 4.5.4**, (4.17). For a triangulation `Γ` of `C`,
`E(x) = -∑_{σ ∈ Γ} μ(σ, 1̂) E_σ(x)`, `μ` the Möbius function of `Γ̂` (p. 552). -/
theorem setGF_solMonoid_eq_neg_sum_mu (hΓ : IsTriangulation (solCone Φ) Γ) :
    setGF (solMonoid Φ : Set (ι → ℕ)) =
      -∑ σ : {σ // σ ∈ Γ}, mu ℤ (TriangHat.of σ) ⊤ • setGF (latticePts σ.1) :=
  sorry

/-- **Lemma 4.5.4**, (4.18). For `E` positive and a triangulation `Γ` of `C`,
`Ē(x) = ∑_{σ ∈ Γ°} Ē_σ(x)` (p. 552). -/
theorem setGF_posSolSet_eq_sum (hE : IsPositiveMonoid Φ) (hΓ : IsTriangulation (solCone Φ) Γ) :
    setGF (posSolSet Φ) = ∑ σ ∈ triangInterior (solCone Φ) Γ, setGF (latticePtsOpen Γ σ) :=
  sorry

end

section

variable {ι : Type*}

/-- `D_F` and `D̄_F` are finite sets (p. 553). -/
theorem paraSet_finite_and_paraSetBar_finite [Finite ι] {t : ℕ} (α : Fin t → ι → ℕ) :
    (paraSet α).Finite ∧ (paraSetBar α).Finite :=
  sorry

/-- Lemma 4.5.6 (first part): for a face `σ` of a triangulation of the solution cone `C`, the
monoid `E_σ` is simplicial, and any nonzero integer vectors on the extreme rays of `σ`, one on
each ray, are quasigenerators of `E_σ`. -/
theorem isSimplicialMonoid_latticePts [Fintype ι] {κ : Type*} {Φ : Matrix κ ι ℤ}
    {Γ : Finset (PointedCone ℚ (ι → ℚ))} (hΓ : IsTriangulation (solCone Φ) Γ)
    {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) :
    IsSimplicialMonoid (latticePts σ) ∧
      ∀ (t : ℕ) (α : Fin t → ι → ℕ), (∀ i, α i ≠ 0) →
        (∀ i, ∃ R, IsExtremeRay σ R ∧ castQ (α i) ∈ R) →
        (∀ R, IsExtremeRay σ R → ∃! i, castQ (α i) ∈ R) →
        IsQuasigenerators (latticePts σ) α :=
  sorry

/-- Lemma 4.5.6 (second part): the interior (4.21) of `E_σ` is the set `Ē_σ` of (4.16). -/
theorem simplicialInterior_eq_latticePtsOpen [Fintype ι] {κ : Type*} {Φ : Matrix κ ι ℤ}
    {Γ : Finset (PointedCone ℚ (ι → ℚ))}
    (hΓ : IsTriangulation (solCone Φ) Γ) {σ : PointedCone ℚ (ι → ℚ)} (hσ : σ ∈ Γ) {t : ℕ}
    {α : Fin t → ι → ℕ} (hα : IsQuasigenerators (latticePts σ) α) :
    simplicialInterior α = latticePtsOpen Γ σ :=
  sorry

/-- Lemma 4.5.7 (i): every `γ ∈ F` is uniquely `β + a₁α₁ + ⋯ + a_tα_t` with `β ∈ D_F` and
`aᵢ ∈ ℕ`, and every such vector lies in `F`. -/
theorem bijOn_paraSet_add_sum {F : Set (ι → ℕ)} {t : ℕ} {α : Fin t → ι → ℕ}
    (h : IsQuasigenerators F α) :
    Set.BijOn (fun p : (ι → ℕ) × (Fin t → ℕ) => p.1 + ∑ i, p.2 i • α i)
      (paraSet α ×ˢ Set.univ) F :=
  sorry

/-- Lemma 4.5.7 (ii): every `γ ∈ F̄` is uniquely `β̄ + a₁α₁ + ⋯ + a_tα_t` with `β̄ ∈ D̄_F` and
`aᵢ ∈ ℕ`, and every such vector lies in `F̄`. -/
theorem bijOn_paraSetBar_add_sum {F : Set (ι → ℕ)} {t : ℕ} {α : Fin t → ι → ℕ}
    (h : IsQuasigenerators F α) :
    Set.BijOn (fun p : (ι → ℕ) × (Fin t → ℕ) => p.1 + ∑ i, p.2 i • α i)
      (paraSetBar α ×ˢ Set.univ) (simplicialInterior α) :=
  sorry

/-- Corollary 4.5.8, (4.24): `F(x) = (∑_{β ∈ D_F} x^β) ∏_{i=1}^t (1 - x^{αᵢ})⁻¹`, with the
denominator cleared. -/
theorem setGF_mul_prod_one_sub_monoVec [Fintype ι] {F : Set (ι → ℕ)} {t : ℕ} {α : Fin t → ι → ℕ}
    (h : IsQuasigenerators F α) :
    setGF F * ∏ i, (1 - (monoVec (α i) : MvPowerSeries ι ℤ)) = setGF (paraSet α) :=
  sorry

/-- Corollary 4.5.8, (4.25): `F̄(x) = (∑_{β ∈ D̄_F} x^β) ∏_{i=1}^t (1 - x^{αᵢ})⁻¹`, with the
denominator cleared. -/
theorem setGF_simplicialInterior_mul_prod_one_sub_monoVec [Fintype ι] {F : Set (ι → ℕ)}
    {t : ℕ} {α : Fin t → ι → ℕ} (h : IsQuasigenerators F α) :
    setGF (simplicialInterior α) * ∏ i, (1 - (monoVec (α i) : MvPowerSeries ι ℤ)) =
      setGF (paraSetBar α) :=
  sorry

/-- Lemma 4.5.12: `D̄_F = {α - β : β ∈ D_F}`, where `α = α₁ + ⋯ + α_t`. -/
theorem paraSetBar_eq_image_sub {t : ℕ} (α : Fin t → ι → ℕ) :
    paraSetBar α = (fun β => (∑ i, α i) - β) '' paraSet α :=
  sorry

/-- Lemma 4.5.13: for a simplicial monoid `F` with `t` quasigenerators,
`F̄(x) = (-1)^t F(1/x)` as rational functions. -/
theorem simplicialInterior_ratFunc_eq [Finite ι] {F : Set (ι → ℕ)} {t : ℕ} {α : Fin t → ι → ℕ}
    (h : IsQuasigenerators F α) {N D N' D' : MvPolynomial ι ℤ} (hF : IsPresentation (setGF F) N D)
    (hF' : IsPresentation (setGF (simplicialInterior α)) N' D') :
    algebraMap _ (MvRatFunc ι) N' / algebraMap _ (MvRatFunc ι) D' =
      (-1) ^ t * (invVars N / invVars D) :=
  sorry

/-- The generating function of a simplicial monoid is a rational function: it has a
presentation (Corollary 4.5.8 with `D_F` finite). -/
theorem exists_isPresentation_setGF_of_isQuasigenerators [Finite ι] {F : Set (ι → ℕ)} {t : ℕ}
    {α : Fin t → ι → ℕ} (h : IsQuasigenerators F α) :
    (∃ N D, IsPresentation (setGF F) N D) ∧
      ∃ N D, IsPresentation (setGF (simplicialInterior α)) N D :=
  sorry

/-- A simplicial monoid with quasigenerators exists in every dimension: the unit vectors are
quasigenerators of `ℕ^ι` (a witness for the hypotheses of Lemmas 4.5.7-4.5.13). -/
theorem isQuasigenerators_univ_single [Fintype ι] [DecidableEq ι] :
    IsQuasigenerators (Set.univ : Set (ι → ℕ))
      (fun i : Fin (Fintype.card ι) => Pi.single ((Fintype.equivFin ι).symm i) 1) :=
  sorry

end

section

variable {ι κ : Type*} [Fintype ι]

/-- Proposition 4.5.10, (i) = (iv): `CF(E)` is the set of nonzero `β ∈ E` of minimal support
(among the nonzero elements of `E`) that are not of the form `nβ'` with `n > 1`, `β' ∈ E`. -/
theorem cfSet_solMonoid_eq_minimal_support (Φ : Matrix κ ι ℤ) :
    cfSet (solMonoid Φ : Set (ι → ℕ)) =
      {β | β ∈ solMonoid Φ ∧ β ≠ 0 ∧ (∀ α ∈ solMonoid Φ, α ≠ 0 → ¬vecSupp α ⊂ vecSupp β) ∧
        ∀ n : ℕ, 1 < n → ∀ β' ∈ solMonoid Φ, β ≠ n • β'} :=
  sorry

/-- Proposition 4.5.10, (i) = (iii): `CF(E)` is the set of `β ∈ E` lying on an extreme ray of the
solution cone `C` that are not of the form `nβ'` with `n > 1`, `β' ∈ E`. -/
theorem cfSet_solMonoid_eq_extremeRay (Φ : Matrix κ ι ℤ) :
    cfSet (solMonoid Φ : Set (ι → ℕ)) =
      {β | β ∈ solMonoid Φ ∧ (∃ R, IsExtremeRay (solCone Φ) R ∧ castQ β ∈ R) ∧
        ∀ n : ℕ, 1 < n → ∀ β' ∈ solMonoid Φ, β ≠ n • β'} :=
  sorry

/-- Proposition 4.5.10, (i) = (ii): for a triangulation `Γ` of the solution cone `C` whose
extreme rays are those of `C`, `CF(E) = ⋃_{σ ∈ Γ} CF(E_σ)`. -/
theorem cfSet_solMonoid_eq_iUnion (Φ : Matrix κ ι ℤ) {Γ : Finset (PointedCone ℚ (ι → ℚ))}
    (hΓ : IsTriangulation (solCone Φ) Γ)
    (hrays : ∀ R, R ∈ Γ ∧ coneDim R = 1 ↔ IsExtremeRay (solCone Φ) R) :
    cfSet (solMonoid Φ : Set (ι → ℕ)) = ⋃ σ ∈ Γ, cfSet (latticePts σ) :=
  sorry

/-- Theorem 4.5.11 (`E(x)`): `E(x)` is a rational function with denominator
`D(x) = ∏_{β ∈ CF(E)} (1 - x^β)`. -/
theorem exists_isPresentation_setGF_solMonoid (Φ : Matrix κ ι ℤ) :
    ∃ N, IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N
      (cfDenom (solMonoid Φ : Set (ι → ℕ))) :=
  sorry

/-- Theorem 4.5.11 (`Ē(x)`): `Ē(x)` is a rational function with denominator
`D(x) = ∏_{β ∈ CF(E)} (1 - x^β)`. -/
theorem exists_isPresentation_setGF_posSolSet (Φ : Matrix κ ι ℤ) :
    ∃ N, IsPresentation (setGF (posSolSet Φ)) N (cfDenom (solMonoid Φ : Set (ι → ℕ))) :=
  sorry

/-- Theorem 4.5.11 (`E(x)` in lowest terms): the denominator `D(x)` divides the denominator of
every presentation of `E(x)`. -/
theorem cfDenom_dvd_of_isPresentation_setGF_solMonoid (Φ : Matrix κ ι ℤ)
    {N' D' : MvPolynomial ι ℤ} (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N' D') :
    cfDenom (solMonoid Φ : Set (ι → ℕ)) ∣ D' :=
  sorry

/-- Theorem 4.5.11 (`Ē(x)` in lowest terms): for `E` positive, the denominator `D(x)` divides the
denominator of every presentation of `Ē(x)`. -/
theorem cfDenom_dvd_of_isPresentation_setGF_posSolSet {Φ : Matrix κ ι ℤ}
    (hE : IsPositiveMonoid Φ) {N' D' : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (posSolSet Φ)) N' D') :
    cfDenom (solMonoid Φ : Set (ι → ℕ)) ∣ D' :=
  sorry

end

section

open Polynomial
variable {ι κ : Type*} [Fintype ι]

/-- Theorem 4.5.14 (the reciprocity theorem for linear homogeneous diophantine equations): if `E`
is positive and `d = dim C`, then `Ē(x) = (-1)^d E(1/x)` as rational functions. -/
theorem posSolSet_ratFunc_eq {Φ : Matrix κ ι ℤ} (hE : IsPositiveMonoid Φ)
    {N D N' D' : MvPolynomial ι ℤ} (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D)
    (h' : IsPresentation (setGF (posSolSet Φ)) N' D') :
    algebraMap _ (MvRatFunc ι) N' / algebraMap _ (MvRatFunc ι) D' =
      (-1) ^ solDim Φ * (invVars N / invVars D) :=
  sorry

/-- Corollary 4.5.16: for `E` positive and `γ ∈ ℤ^ι`, `E(1/x) = (-1)^d x^γ E(x)` if and only if
`Ē = γ + E` as subsets of `ℤ^ι`. -/
theorem invVars_div_eq_laurentMono_mul_iff {Φ : Matrix κ ι ℤ} (hE : IsPositiveMonoid Φ)
    (γ : ι → ℤ) {N D : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D) :
    invVars N / invVars D =
        (-1) ^ solDim Φ * laurentMono γ *
          (algebraMap _ (MvRatFunc ι) N / algebraMap _ (MvRatFunc ι) D) ↔
      (fun α i => (α i : ℤ)) '' posSolSet Φ =
        (fun α i => γ i + (α i : ℤ)) '' (solMonoid Φ : Set (ι → ℕ)) :=
  sorry

/-- Under the hypotheses of Lemma 4.5.17 (every level set `{α ∈ E : L(α) = r}`, `r ∈ ℕ`, is finite,
and some `r > 0` has `g(r) > 0`), the specialization `D(λ^{a₁}, …, λ^{a_m})` of the denominator
`D(x) = ∏_{β ∈ CF(E)} (1 - x^β)` is nonzero (p. 559). -/
theorem specRat_cfDenom_ne_zero {Φ : Matrix κ ι ℤ} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ a r) :
    specRat a (cfDenom (solMonoid Φ : Set (ι → ℕ))) ≠ 0 :=
  sorry

/-- Lemma 4.5.17 (i): if every level set `{α ∈ E : a₁α₁ + ⋯ + a_mα_m = r}`, `r ∈ ℕ`, is finite and
`g(r) > 0` for some `r > 0`, then `G(λ) = ∑_{r ≥ 0} g(r) λ^r` is the rational function
`E(λ^{a₁}, …, λ^{a_m})`: for every presentation `(N, D)` of `E(x)` with `D(λ^a) ≠ 0`, `G(λ)` is the
expansion of `N(λ^a) / D(λ^a)`. -/
theorem levelGF_eq_specRat {Φ : Matrix κ ι ℤ} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ a r) {N D : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D) (hD : specRat a D ≠ 0) :
    ∃ P Q : ℤ[X], Q.coeff 0 = 1 ∧ levelGF Φ a * (Q : PowerSeries ℤ) = (P : PowerSeries ℤ) ∧
      algebraMap ℚ[X] (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) /
          algebraMap ℚ[X] (RatFunc ℚ) (Q.map (Int.castRingHom ℚ)) =
        specRat a N / specRat a D :=
  sorry

/-- Lemma 4.5.17 (ii): under the hypotheses of Lemma 4.5.17, `deg G(λ) < 0`. -/
theorem intDegree_specRat_div_lt_zero {Φ : Matrix κ ι ℤ} {a : ι → ℤ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, a i * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ a r) {N D : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D) (hD : specRat a D ≠ 0) :
    (specRat a N / specRat a D).intDegree < 0 :=
  sorry

/-- Lemma 4.5.17 with `a ∈ ℕ^ι`, in cleared polynomial form: `G(λ) · Q(λ) = P(λ)` with
`Q(λ) = ∏_{β ∈ CF(E)} (1 - λ^{L(β)})` and `deg P < deg Q` (p. 559). -/
theorem exists_levelGF_mul_eq_of_degree_lt {Φ : Matrix κ ι ℤ} {a : ι → ℕ}
    (hfin : ∀ r : ℕ, {α : ι → ℕ | α ∈ solMonoid Φ ∧ ∑ i, (a i : ℤ) * (α i : ℤ) = r}.Finite)
    (hpos : ∃ r : ℕ, 0 < r ∧ 0 < levelCount Φ (fun i => (a i : ℤ)) r) :
    ∃ P : ℤ[X],
      P.degree <
          (∏ᶠ β ∈ cfSet (solMonoid Φ : Set (ι → ℕ)), (1 - X ^ ∑ i, a i * β i) : ℤ[X]).degree ∧
        levelGF Φ (fun i => (a i : ℤ)) *
            ((∏ᶠ β ∈ cfSet (solMonoid Φ : Set (ι → ℕ)), (1 - X ^ ∑ i, a i * β i) : ℤ[X]) :
              PowerSeries ℤ) =
          (P : PowerSeries ℤ) :=
  sorry

/-- The specialized reciprocity: for `E` positive and `a ∈ ℤ^ι`, `Ḡ(λ) = (-1)^d G(1/λ)`, where
`Ḡ(λ) = Ē(λ^{a₁}, …, λ^{a_m})` and `G(1/λ) = E(λ^{-a₁}, …, λ^{-a_m})`, for presentations whose
specialized denominators are nonzero (pp. 559, 562). -/
theorem specRat_posSolSet_div_eq {Φ : Matrix κ ι ℤ} (hE : IsPositiveMonoid Φ) {a : ι → ℤ}
    {N D N' D' : MvPolynomial ι ℤ}
    (h : IsPresentation (setGF (solMonoid Φ : Set (ι → ℕ))) N D)
    (h' : IsPresentation (setGF (posSolSet Φ)) N' D') (hD : specRat a D ≠ 0)
    (hD' : specRat a D' ≠ 0) :
    specRat a N' / specRat a D' = (-1) ^ solDim Φ * (specRat (-a) N / specRat (-a) D) :=
  sorry

/-- The hypotheses of Theorem 4.5.14 and Lemma 4.5.17 can hold together: for the empty system in
one variable, `E = ℕ` is positive, every level set of `L(α) = α₁` is finite, and `g(1) > 0`. -/
theorem isPositiveMonoid_and_level_hyps_witness :
    IsPositiveMonoid (0 : Matrix (Fin 0) (Fin 1) ℤ) ∧
      (∀ r : ℕ, {α : Fin 1 → ℕ | α ∈ solMonoid (0 : Matrix (Fin 0) (Fin 1) ℤ) ∧
        ∑ i, (1 : ℤ) * (α i : ℤ) = r}.Finite) ∧
      ∃ r : ℕ, 0 < r ∧ 0 < levelCount (0 : Matrix (Fin 0) (Fin 1) ℤ) (fun _ => 1) r :=
  sorry

end

section

open Finset Polynomial _root_.Matrix

/-- For `n ≥ 1`, the completely fundamental elements of the monoid of `n × n` matrices over `ℕ`
with equal line sums are exactly the `n!` permutation matrices. -/
theorem cfSet_equalLineSumMonoid {n : ℕ} (hn : 1 ≤ n) :
    cfSet (equalLineSumMonoid n) = Set.range fun σ : Equiv.Perm (Fin n) => σ.permMatrix ℕ :=
  sorry

/-- Every completely fundamental element of the monoid of symmetric `n × n` matrices over `ℕ` with
equal line sums is either a permutation matrix `π` or of the form `π + πᵗ` with `π` a permutation
matrix. -/
theorem cfSet_symEqualLineSumMonoid_subset (n : ℕ) :
    cfSet (symEqualLineSumMonoid n) ⊆
      (Set.range fun σ : Equiv.Perm (Fin n) => σ.permMatrix ℕ) ∪
        Set.range fun σ : Equiv.Perm (Fin n) => σ.permMatrix ℕ + (σ.permMatrix ℕ)ᵀ :=
  sorry

end

section

open Finset Polynomial Pointwise

/-- **Proposition 4.6.2**, polynomiality: for `n ≥ 1`, `H_n(r)` is a polynomial in `r` of degree
`(n - 1)²`. -/
theorem exists_polynomial_natDegree_eval_eq_magicCount {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℚ[X], p.natDegree = (n - 1) ^ 2 ∧ ∀ r : ℕ, p.eval (r : ℚ) = magicCount n r :=
  sorry

/-- **Proposition 4.6.2**, (4.29), first line: for `n ≥ 1` the polynomial `H_n(r)` vanishes at
`r = -1, -2, …, -n + 1`. -/
theorem eval_neg_eq_zero_of_eval_eq_magicCount {n : ℕ} (hn : 1 ≤ n) (p : ℚ[X])
    (hp : ∀ r : ℕ, p.eval (r : ℚ) = magicCount n r) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    p.eval (-(k : ℚ)) = 0 :=
  sorry

/-- **Proposition 4.6.2**, (4.29), second line: for `n ≥ 1` the polynomial `H_n(r)` satisfies
`(-1)^{n-1} H_n(-n - r) = H_n(r)`, for every `r`. -/
theorem neg_one_pow_mul_eval_neg_sub_eq_of_eval_eq_magicCount {n : ℕ} (hn : 1 ≤ n) (p : ℚ[X])
    (hp : ∀ r : ℕ, p.eval (r : ℚ) = magicCount n r) (r : ℚ) :
    (-1) ^ (n - 1) * p.eval (-(n : ℚ) - r) = p.eval r :=
  sorry

/-- **Proposition 4.6.4**, first part: for `n ≥ 1` there are polynomials `P_n` and `Q_n` with
`deg P_n = n(n - 1)/2` and `S_n(r) = P_n(r) + (-1)^r Q_n(r)` for all `r ∈ ℕ`. -/
theorem exists_natDegree_eq_choose_symMagicCount_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ P Q : ℚ[X], P.natDegree = n.choose 2 ∧
      ∀ r : ℕ, (symMagicCount n r : ℚ) = P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ) :=
  sorry

/-- **Proposition 4.6.4**, second part: for `n ≥ 1`, with `S_n(r) = P_n(r) + (-1)^r Q_n(r)`
extended to all integers `r`, we have `S_n(-1) = S_n(-2) = ⋯ = S_n(-n + 1) = 0`. -/
theorem eval_neg_add_neg_one_pow_mul_eval_neg_eq_zero_of_symMagicCount_eq {n : ℕ} (hn : 1 ≤ n)
    (P Q : ℚ[X])
    (hPQ : ∀ r : ℕ, (symMagicCount n r : ℚ) = P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ))
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    P.eval (-(k : ℚ)) + (-1) ^ k * Q.eval (-(k : ℚ)) = 0 :=
  sorry

/-- **Proposition 4.6.4**, third part: for `n ≥ 1`, with `S_n(r) = P_n(r) + (-1)^r Q_n(r)`
extended to all integers `r`, we have `S_n(-n - r) = (-1)^{n(n-1)/2} S_n(r)` for every `r ∈ ℤ`. -/
theorem eval_neg_sub_add_neg_one_zpow_eq_of_symMagicCount_eq {n : ℕ} (hn : 1 ≤ n) (P Q : ℚ[X])
    (hPQ : ∀ r : ℕ, (symMagicCount n r : ℚ) = P.eval (r : ℚ) + (-1) ^ r * Q.eval (r : ℚ))
    (r : ℤ) :
    P.eval ((-(n : ℤ) - r : ℤ) : ℚ) +
        (-1 : ℚ) ^ (-(n : ℤ) - r) * Q.eval ((-(n : ℤ) - r : ℤ) : ℚ) =
      (-1) ^ n.choose 2 * (P.eval (r : ℚ) + (-1 : ℚ) ^ r * Q.eval (r : ℚ)) :=
  sorry

end

section

open Finset Polynomial Pointwise
variable {ι : Type*}

/-- For every finite index type there is a nonempty bounded polyhedron cut out by rational
inequalities all of whose points have nonnegative coordinates: the point `0`, cut out by
`-αⱼ ≤ 0` for every `j` and `∑ⱼ αⱼ ≤ 0`. -/
theorem exists_hPolyhedron_nonempty_isBounded_nonneg [Fintype ι] :
    ∃ (k : ℕ) (δ : Fin k → ι → ℚ) (a : Fin k → ℚ), (hPolyhedron δ a).Nonempty ∧
      Bornology.IsBounded (hPolyhedron δ a) ∧ ∀ α ∈ hPolyhedron δ a, ∀ j, 0 ≤ α j :=
  sorry

/-- **Lemma 4.6.6.** Let `P` be a nonempty bounded polyhedron cut out by `α · δᵢ ≤ aᵢ`. A nonzero
vector `(γ, t) ∈ ℕ^ι × ℕ` belongs to `E_P` if and only if `t > 0` and `γ / t ∈ P`. -/
theorem mem_ehrhartMonoid_iff [Fintype ι] {k : ℕ} {δ : Fin k → ι → ℚ} {a : Fin k → ℚ}
    {P : Set (ι → ℝ)} (hPδ : P = hPolyhedron δ a) (hne : P.Nonempty) (hb : Bornology.IsBounded P)
    {x : (ι → ℕ) × ℕ} (hx : x ≠ 0) :
    x ∈ ehrhartMonoid δ a ↔ 0 < x.2 ∧ (fun j => (x.1 j : ℝ) / x.2) ∈ P :=
  sorry

/-- **Lemma 4.6.7.** Let `P ≥ 0` be a nonempty bounded polyhedron cut out by `α · δᵢ ≤ aᵢ`, with
vertex set `V`. Then `CF(E_P) = {((den α) α, den α) : α ∈ V}`: an element `(γ, t)` of
`ℕ^ι × ℕ` is completely fundamental in `E_P` if and only if `t > 0`, `γ / t` is a vertex of `P`,
and `t = den (γ / t)`. -/
theorem isCompletelyFundamental_ehrhartMonoid_iff [Fintype ι] {k : ℕ} {δ : Fin k → ι → ℚ}
    {a : Fin k → ℚ} {P : Set (ι → ℝ)} (hPδ : P = hPolyhedron δ a) (hne : P.Nonempty)
    (hb : Bornology.IsBounded P) (hnonneg : ∀ α ∈ P, ∀ j, 0 ≤ α j) (x : (ι → ℕ) × ℕ) :
    IsCompletelyFundamental (ehrhartMonoid δ a) x ↔
      0 < x.2 ∧ (fun j => (x.1 j : ℝ) / x.2) ∈ P.extremePoints ℝ ∧
        x.2 = vecDen (fun j => (x.1 j : ℚ) / x.2) :=
  sorry

end

section

open Finset Polynomial
variable {ι : Type*}

/-- **Theorem 4.6.8**, rationality. The Ehrhart series of the rational polytope `P = conv s` is a
rational function of negative degree with denominator `∏_{α ∈ V} (1 - λ^{den α})`, `V` the vertex
set of `P`. -/
theorem exists_natDegree_lt_ehrhartSeries_mul_ehrhartDenominator [Fintype ι] {s : Finset (ι → ℚ)}
    (hs : s.Nonempty) {P : Set (ι → ℝ)} (hP : P = convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))) :
    ∃ N : ℚ[X], N.natDegree < (ehrhartDenominator s).natDegree ∧
      ehrhartSeries P * (ehrhartDenominator s : PowerSeries ℚ) = (N : PowerSeries ℚ) :=
  sorry

/-- The Ehrhart series of a rational polytope is a rational function: it can be written as a
quotient `N / D` of coprime polynomials with `D(0) ≠ 0`. -/
theorem exists_isCoprime_ehrhartSeries_mul_eq [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) :
    ∃ N D : ℚ[X], IsCoprime N D ∧ D.coeff 0 ≠ 0 ∧
      ehrhartSeries P * (D : PowerSeries ℚ) = (N : PowerSeries ℚ) :=
  sorry

/-- **Theorem 4.6.8**, quasipolynomiality. For the rational polytope `P = conv s`, `i(P, n)` is a
quasipolynomial in `n ≥ 0` whose quasiperiod is the least common multiple of the denominators
of the vertices of `P`; in particular its value at `n = 0` is `i(P, 0) = 1`. -/
theorem isQuasipolynomial_ehrhartCount [Fintype ι] {s : Finset (ι → ℚ)} (hs : s.Nonempty)
    {P : Set (ι → ℝ)} (hP : P = convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))) :
    IsQuasipolynomial ((polytopeVertices s).lcm vecDen) (fun n => (ehrhartCount P n : ℚ)) :=
  sorry

/-- **Theorem 4.6.8**, the pole at `1`. If the Ehrhart series of a nonempty rational polytope `P`
is written in lowest terms `N / D`, then `λ = 1` is a root of `D` of multiplicity `dim P + 1`. -/
theorem rootMultiplicity_one_eq_polytopeDim_add_one [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hne : P.Nonempty) {N D : ℚ[X]} (hND : IsCoprime N D)
    (hF : ehrhartSeries P * (D : PowerSeries ℚ) = (N : PowerSeries ℚ)) :
    D.rootMultiplicity 1 = polytopeDim P + 1 :=
  sorry

/-- **Theorem 4.6.8**, the order of the poles. If the Ehrhart series of a nonempty rational
polytope `P` is written in lowest terms `N / D`, then no complex number is a root of `D` of
multiplicity greater than `dim P + 1`. -/
theorem rootMultiplicity_le_polytopeDim_add_one [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hne : P.Nonempty) {N D : ℚ[X]} (hND : IsCoprime N D)
    (hF : ehrhartSeries P * (D : PowerSeries ℚ) = (N : PowerSeries ℚ)) (z : ℂ) :
    (D.map (algebraMap ℚ ℂ)).rootMultiplicity z ≤ polytopeDim P + 1 :=
  sorry

/-- **Theorem 4.6.9** (reciprocity for Ehrhart quasipolynomials). If `q : ℤ → ℚ` is a
quasipolynomial agreeing with `i(P, n)` for `n ≥ 1`, where `P` is a nonempty rational polytope,
then `ī(P, n) = (-1)^{dim P} q(-n)` for `n ≥ 1`. -/
theorem interiorEhrhartCount_eq_neg_one_pow_mul_of_isQuasipolynomialInt [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsRationalPolytope P) (hne : P.Nonempty) {N : ℕ} {q : ℤ → ℚ}
    (hq : IsQuasipolynomialInt N q) (hqP : ∀ n : ℕ, 0 < n → q n = ehrhartCount P n) :
    ∀ n : ℕ, 0 < n →
      (interiorEhrhartCount P n : ℚ) = (-1) ^ polytopeDim P * q (-(n : ℤ)) :=
  sorry

/-- **Corollary 4.6.11**, `i(P, n)`. For a nonempty integral polytope `P`, `i(P, n)` is a
polynomial function of `n ≥ 0` of degree `dim P` (with value `1` at `n = 0`). -/
theorem IsIntegralPolytope.exists_natDegree_eq_ehrhartCount [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) (hne : P.Nonempty) :
    ∃ p : ℚ[X], p.natDegree = polytopeDim P ∧ ∀ n : ℕ, p.eval (n : ℚ) = ehrhartCount P n :=
  sorry

/-- **Corollary 4.6.11**, `ī(P, n)`. For a nonempty integral polytope `P`, `ī(P, n)` is a
polynomial function of `n ≥ 1` of degree `dim P`. -/
theorem IsIntegralPolytope.exists_natDegree_eq_interiorEhrhartCount [Finite ι] {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) (hne : P.Nonempty) :
    ∃ p : ℚ[X], p.natDegree = polytopeDim P ∧
      ∀ n : ℕ, 0 < n → p.eval (n : ℚ) = interiorEhrhartCount P n :=
  sorry

/-- **Corollary 4.6.11**, reciprocity. If the polynomial `p` gives `i(P, n)` for all `n ≥ 0`,
where `P` is a nonempty integral polytope, then `ī(P, n) = (-1)^{dim P} p(-n)` for `n ≥ 1`. -/
theorem IsIntegralPolytope.interiorEhrhartCount_eq_neg_one_pow_mul_eval_neg [Finite ι]
    {P : Set (ι → ℝ)}
    (hP : IsIntegralPolytope P) (hne : P.Nonempty) {p : ℚ[X]}
    (hp : ∀ n : ℕ, p.eval (n : ℚ) = ehrhartCount P n) :
    ∀ n : ℕ, 0 < n →
      (interiorEhrhartCount P n : ℚ) = (-1) ^ polytopeDim P * p.eval (-(n : ℚ)) :=
  sorry

end

section

open Finset Polynomial Pointwise
variable {ι : Type*}

/-- A nonempty integral convex polytope has a lattice chart of dimension `dim P`: the lattice
points of its affine span form a translate of a sublattice `L ≅ ℤ^d` of `ℤ^ι` (p. 569). -/
theorem exists_isLatticeChart [Finite ι] {P : Set (ι → ℝ)} (hP : IsIntegralPolytope P)
    (hne : P.Nonempty) :
    ∃ ψ : (Fin (polytopeDim P) → ℝ) →ᵃ[ℝ] (ι → ℝ), IsLatticeChart P ψ :=
  sorry

/-- The relative volume `ν(P)` does not depend on the choice of the lattice chart: every lattice
chart `ψ` of `P` gives `ν(P) = vol(ψ⁻¹(P))` (p. 569). -/
theorem relVolume_eq_volume_preimage [Finite ι] {P : Set (ι → ℝ)}
    (ψ : (Fin (polytopeDim P) → ℝ) →ᵃ[ℝ] (ι → ℝ)) (hψ : IsLatticeChart P ψ) :
    relVolume P = (MeasureTheory.volume (ψ ⁻¹' P)).toReal :=
  sorry

/-- **Proposition 4.6.13.** The leading coefficient of the Ehrhart polynomial `i(P, n)` of a
nonempty integral convex polytope `P` is its relative volume `ν(P)` (p. 569). -/
theorem leadingCoeff_eq_relVolume [Finite ι] {P : Set (ι → ℝ)} (hP : IsIntegralPolytope P)
    (hne : P.Nonempty) (p : ℚ[X]) (hp : ∀ n : ℕ, p.eval (n : ℚ) = ehrhartCount P n) :
    (p.leadingCoeff : ℝ) = relVolume P :=
  sorry

/-- **Corollary 4.6.14.** Any `d` of the numbers `i(P, 1), ī(P, 1), i(P, 2), ī(P, 2), …`
determine the relative volume of an integral convex `d`-polytope `P`: if `P` and `Q` are nonempty
integral convex polytopes of the same dimension `d`, `S` is a set of `d` nonzero integers, and
`i(P, k) = i(Q, k)` for the positive `k ∈ S` and `ī(P, -k) = ī(Q, -k)` for the negative `k ∈ S`,
then `ν(P) = ν(Q)` (p. 570). -/
theorem relVolume_eq_of_ehrhartCount_eq [Finite ι] {κ : Type*} [Finite κ] {P : Set (ι → ℝ)}
    {Q : Set (κ → ℝ)} (hP : IsIntegralPolytope P) (hPne : P.Nonempty)
    (hQ : IsIntegralPolytope Q) (hQne : Q.Nonempty) (hdim : polytopeDim P = polytopeDim Q)
    (S : Finset ℤ) (hS0 : (0 : ℤ) ∉ S) (hScard : S.card = polytopeDim P)
    (hpos : ∀ k ∈ S, 0 < k → ehrhartCount P k.toNat = ehrhartCount Q k.toNat)
    (hneg : ∀ k ∈ S, k < 0 →
      interiorEhrhartCount P (-k).toNat = interiorEhrhartCount Q (-k).toNat) :
    relVolume P = relVolume Q :=
  sorry

end

section

open Finset Polynomial
open scoped _root_.Matrix

/-- Theorem 4.7.1: the `(u, v)` entry of the `n`-th power of the weighted adjacency matrix is the
weight `A_uv(n)` of the walks of length `n` from `u` to `v` (with `A⁰ = I`). -/
theorem FinDigraph.adjMatrix_pow_apply {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [CommSemiring R] (D : FinDigraph V E) (w : E → R) (n : ℕ) (u v : V) :
    (D.adjMatrix w ^ n) u v = D.walkWeight w n u v :=
  sorry

/-- Theorem 4.7.2, eq. (4.34), with the denominator cleared:
`F_ij(D, λ) · det(I - λA) = adj(I - λA)_ij`. Here `charpolyRev A = det(I - λA)`, and the adjugate
entry is the signed minor `(-1)^{i+j} det(I - λA : j, i)` of the book
(`Matrix.adjugate_fin_succ_eq_det_submatrix`, for vertices `Fin (p + 1)`). -/
theorem FinDigraph.walkGF_mul_charpolyRev {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [CommRing R] (D : FinDigraph V E) (w : E → R) (i j : V) :
    D.walkGF w i j * ((D.adjMatrix w).charpolyRev : PowerSeries R) =
      (((1 - (X : R[X]) • (D.adjMatrix w).map C).adjugate i j : R[X]) : PowerSeries R) :=
  sorry

/-- Theorem 4.7.2, second sentence: `F_ij(D, λ)` is a rational function of degree less than the
multiplicity `n₀` of `0` as an eigenvalue of `A`. With `p` vertices: `deg det(I - λA) = p - n₀`,
`deg adj(I - λA)_ij ≤ p - 1`, and hence `deg adj(I - λA)_ij < deg det(I - λA) + n₀` (also when
the numerator is `0`). -/
theorem FinDigraph.natDegree_adjugate_lt {V E R : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [CommRing R] [Nontrivial R] (D : FinDigraph V E) (w : E → R) (i j : V) :
    (D.adjMatrix w).charpolyRev.natDegree =
        Fintype.card V - (D.adjMatrix w).charpoly.rootMultiplicity 0 ∧
      ((1 - (X : R[X]) • (D.adjMatrix w).map C).adjugate i j).natDegree + 1 ≤ Fintype.card V ∧
      ((1 - (X : R[X]) • (D.adjMatrix w).map C).adjugate i j).natDegree <
        (D.adjMatrix w).charpolyRev.natDegree + (D.adjMatrix w).charpoly.rootMultiplicity 0 :=
  sorry

/-- Corollary 4.7.3: with `Q(λ) = det(I - λA)`, `∑_{n ≥ 1} C_D(n) λⁿ = -λ Q'(λ) / Q(λ)`, stated
with `Q` cleared. -/
theorem FinDigraph.mk_closedWalkWeight_mul_charpolyRev {V E R : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [CommRing R] (D : FinDigraph V E) (w : E → R) :
    PowerSeries.mk (fun n => if n = 0 then 0 else D.closedWalkWeight w n) *
        ((D.adjMatrix w).charpolyRev : PowerSeries R) =
      ((-(X * derivative (D.adjMatrix w).charpolyRev) : R[X]) : PowerSeries R) :=
  sorry

/-- Corollary 4.7.4, first sentence: for a real symmetric matrix `A` (such as the adjacency matrix
of a graph) with eigenvalues `λ₁, …, λ_p`, and vertices `i, j`, there are real numbers
`c₁, …, c_p` with `(Aⁿ)_ij = c₁λ₁ⁿ + ⋯ + c_pλ_pⁿ` for all `n ≥ 1`. -/
theorem exists_pow_apply_eq_sum_eigenvalues_pow {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (i j : V) :
    ∃ c : V → ℝ, ∀ n ≥ 1, (A ^ n) i j = ∑ k, c k * hA.eigenvalues k ^ n :=
  sorry

/-- Corollary 4.7.4, second sentence: if `U` is real orthogonal and `U⁻¹AU = diag(λ₁, …, λ_p)`,
then `(Aⁿ)_ij = ∑ₖ u_ik λₖⁿ u_jk`. Stated for every `n ≥ 0` (the book has `n ≥ 1`). -/
theorem pow_apply_eq_sum_of_transpose_mul_mul_eq_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    {A U : Matrix V V ℝ} (hU : U ∈ Matrix.orthogonalGroup V ℝ) {d : V → ℝ}
    (hd : Uᵀ * A * U = Matrix.diagonal d) (n : ℕ) (i j : V) :
    (A ^ n) i j = ∑ k, U i k * d k ^ n * U j k :=
  sorry

/-- A real symmetric matrix is orthogonally diagonalizable (p. 576, the hypothesis of the second
sentence of Corollary 4.7.4): there are a real orthogonal `U` and real `d` with
`Uᵀ A U = diag(d)`. -/
theorem exists_mem_orthogonalGroup_transpose_mul_mul_eq_diagonal {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∃ U ∈ Matrix.orthogonalGroup V ℝ, ∃ d : V → ℝ, Uᵀ * A * U = Matrix.diagonal d :=
  sorry

end

section

open Finset Polynomial

/-- **Proposition 4.7.8**, first claim (p. 578): for a finite set `S` and a finite set `F` of
finite words over `S`, the generating function `∑_{n ≥ 0} f(n) λⁿ` of the number `f(n)` of words
in `Sⁿ` with no factor in `F` is rational. -/
theorem isRationalSeries_numAvoidingWords (S : Type*) [Fintype S] (F : Finset (List S)) :
    IsRationalSeries (PowerSeries.mk fun n => (numAvoidingWords S F n : ℚ)) :=
  sorry

/-- **Proposition 4.7.8**, cyclic version (p. 578): for a finite set `S` and a finite set `F` of
finite words over `S`, the number `g(n)` of words in `Sⁿ` with no cyclic factor in `F` satisfies
`∑_{n ≥ 1} g(n) λⁿ = -λ Q'(λ) / Q(λ)` for some `Q ∈ ℚ[λ]` with `Q(0) = 1`. A cyclic factor may
wrap around the word more than once; with that reading ("suitably interpreted for small `n`") the
identity holds for every `n ≥ 1`. -/
theorem exists_numCyclicAvoidingWords_mul_eq_neg_X_mul_derivative (S : Type*) [Fintype S]
    (F : Finset (List S)) :
    ∃ Q : ℚ[X], Q.coeff 0 = 1 ∧
      PowerSeries.mk (fun n => if n = 0 then 0 else (numCyclicAvoidingWords S F n : ℚ)) *
          (Q : PowerSeries ℚ) =
        ((-(X * derivative Q) : ℚ[X]) : PowerSeries ℚ) :=
  sorry

/-- **Proposition 4.7.10(a)** (p. 580): for a finite set `S ⊆ ℤ`, the generating function
`∑_{n ≥ 0} f_S(n) λⁿ` of the number `f_S(n)` of permutations `w ∈ 𝔖ₙ` with `w_i - i ∈ S` for all
`i` is rational. -/
theorem isRationalSeries_numBandPerms (S : Finset ℤ) :
    IsRationalSeries (PowerSeries.mk fun n => (numBandPerms S n : ℚ)) :=
  sorry

/-- **Proposition 4.7.10(b)** (p. 580): for a finite set `S ⊆ ℤ`, the number `g_S(n)` of
permutations `w ∈ 𝔖ₙ` such that every `w_i - i` is congruent modulo `n` to an element of `S`
agrees, for all large `n`, with the coefficients of `-λ Q'(λ) / Q(λ)` for some `Q ∈ ℚ[λ]` with
`Q(0) = 1` (the book's "if we suitably interpret `g_S(n)` for small `n`"). -/
theorem isEventuallyLogDerivGF_numCyclicBandPerms (S : Finset ℤ) :
    IsEventuallyLogDerivGF fun n => (numCyclicBandPerms S n : ℚ) :=
  sorry

end

section

open Finset PowerSeries
open scoped Computability
variable {α R : Type*} [Fintype α] [CommRing R] (w : α → R) (B : Language α)

/-- Proposition 4.7.11 (p. 581): if `B*` is freely generated by `B`, then
`B*(λ) (1 - B(λ)) = 1`, i.e. `B*(λ) = 1 / (1 - B(λ))`. -/
theorem wordGF_kstar_mul_one_sub_eq_one
    (hB : InformationTheory.UniquelyDecodable (B : Set (List α))) :
    wordGF w B∗ * (1 - wordGF w B) = 1 :=
  sorry

/-- The example of p. 581: for `B = {a, ab}` (here `a = 0`, `b = 1`), the monoid `B*` is very
pure. -/
theorem isVeryPure_zero_zero_one : IsVeryPure ({[0], [0, 1]} : Language (Fin 2)) :=
  sorry

end

section

open Finset PowerSeries
open scoped Computability
variable {α R : Type*} [CommRing R] (w : α → R) (B : Language α)

/-- Proposition 4.7.12 (pp. 582-583): if `B*` is freely generated by `B`, then `B*` is very pure
if and only if `uv ∈ B*` and `vu ∈ B*` imply `u ∈ B*` and `v ∈ B*`. -/
theorem isVeryPure_iff_of_uniquelyDecodable
    (hB : InformationTheory.UniquelyDecodable (B : Set (List α))) :
    IsVeryPure B ↔ ∀ u v : List α, u ++ v ∈ B∗ → v ++ u ∈ B∗ → u ∈ B∗ ∧ v ∈ B∗ :=
  sorry

end

section

open Finset PowerSeries
open scoped Computability
variable {α R : Type*} [Fintype α] [CommRing R] (w : α → R) (B : Language α)

/-- Proposition 4.7.13 (p. 583): if `B*` is very pure, then `B̃(λ) = λ B*(λ) B′(λ)`. -/
theorem circGF_eq_X_mul_wordGF_kstar_mul_derivative (hB : IsVeryPure B) :
    circGF w B = X * wordGF w B∗ * d⁄dX R (wordGF w B) :=
  sorry

/-- Proposition 4.7.13 (p. 583), logarithmic-derivative form: if `B*` is very pure, then
`B̃(λ) B*(λ) = λ (B*)′(λ)`. -/
theorem circGF_mul_wordGF_kstar_eq_X_mul_derivative (hB : IsVeryPure B) :
    circGF w B * wordGF w B∗ = X * d⁄dX R (wordGF w B∗) :=
  sorry

/-- Equation (4.41) (p. 583): if `B*` is very pure, then `B*(λ) = exp ∑_{n ≥ 1} g(n) λⁿ / n`. -/
theorem exp_subst_circGF_eq_wordGF_kstar [Algebra ℚ R] (hB : IsVeryPure B) :
    (exp R).subst (PowerSeries.mk fun n => algebraMap ℚ R (n : ℚ)⁻¹ * coeff n (circGF w B)) =
      wordGF w B∗ :=
  sorry

/-- Lemma 4.7.14 (pp. 583-584): if `B*` is very pure, then for all `k` and `n`, `n` times the
weighted count of the words of `Bᵏ` of length `n` equals `k` times the weighted count of their
distinct conjugates. -/
theorem natCast_mul_coeff_wordGF_pow_eq (hB : IsVeryPure B) (k n : ℕ) :
    (n : R) * coeff n (wordGF w (B ^ k)) = (k : R) * coeff n (wordGF w (rotClosure (B ^ k))) :=
  sorry

end

section

open Finset PowerSeries
variable {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → ℕ → R)

/-- Proposition 4.7.20 (p. 594): for `k ≥ 2`, `F(x) = det B_k / det (I - A_k)`, where `det B_k`
is (up to the appropriate sign) the `(1⋯1, 0⋯0)`-entry of the adjugate of `I - A_k`; written with
the denominator cleared. -/
theorem compositionGF_mul_det_eq_adjugate (hk : 2 ≤ k) :
    compositionGF f * (1 - compositionTransferMatrix k f).det =
      (1 - compositionTransferMatrix k f).adjugate (fun _ => true) (fun _ => false) :=
  sorry

/-- Proposition 4.7.20 (p. 594): if each `F_i(x) = ∑_{n ≥ 1} f_i(n) xⁿ` is rational, then so is
`F(x) = ∑_{n ≥ 1} f(n) xⁿ`. -/
theorem isRationalSeries_compositionGF {K : Type*} [Field K] (f : Fin k → ℕ → K) :
    (∀ i, IsRationalSeries (posSeries (f i))) → IsRationalSeries (compositionGF f) :=
  sorry

end

section

open Finset PowerSeries
variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Proposition 5.1.1, (5.2): `E_h = E_f E_g` for `h` the subset convolution (5.1). -/
theorem egf_subsetConvolution (f g : ℕ → K) :
    egf (subsetConvolution f g) = egf f * egf g :=
  sorry

/-- Proposition 5.1.3 (for every `k : ℕ`; the book has `k ∈ ℙ`): `E_h = ∏_{i=1}^k E_{f_i}` for
`h` the sum over weak ordered partitions into `k` blocks. -/
theorem egf_orderedPartitionSum {k : ℕ} (f : Fin k → ℕ → K) :
    egf (orderedPartitionSum f) = ∏ i, egf (f i) :=
  sorry

/-- Proposition 5.1.15, (5.14) and (5.18): if `h₁(n) = f(n) + g(n)` then `E_{h₁} = E_f + E_g`. -/
theorem egf_eq_egf_add_egf (f g h₁ : ℕ → K) (hh : ∀ n, h₁ n = f n + g n) :
    egf h₁ = egf f + egf g :=
  sorry

/-- Proposition 5.1.15, (5.15) and (5.19): if `h₂(n + 1) = (n + 1) f(n)` (and `h₂(0) = 0`, the
only reading of (5.15) at `#S = 0`) then `E_{h₂} = x E_f`. -/
theorem egf_eq_X_mul_egf (f h₂ : ℕ → K) (h0 : h₂ 0 = 0)
    (hh : ∀ n, h₂ (n + 1) = ((n + 1 : ℕ) : K) * f n) :
    egf h₂ = X * egf f :=
  sorry

/-- Proposition 5.1.15, (5.16) and (5.20): if `h₃(n) = f(n + 1)` then `E_{h₃} = E_f'`. -/
theorem egf_eq_derivative_egf (f h₃ : ℕ → K) (hh : ∀ n, h₃ n = f (n + 1)) :
    egf h₃ = d⁄dX K (egf f) :=
  sorry

/-- Proposition 5.1.15, (5.17) and (5.21): if `h₄(n) = n f(n)` then `E_{h₄} = x E_f'`. -/
theorem egf_eq_X_mul_derivative_egf (f h₄ : ℕ → K) (hh : ∀ n, h₄ n = (n : K) * f n) :
    egf h₄ = X * d⁄dX K (egf f) :=
  sorry

/-- Theorem 5.1.4 (the compositional formula), in the book's form: `f : ℙ → K`, `g : ℕ → K` with
`g(0) = 1`, `h(n)` given by (5.3) for `n > 0` and `h(0) = 1`; then `E_h(x) = E_g(E_f(x))`. -/
theorem egf_eq_subst_of_partitionSum (f g h : ℕ → K) (hf : f 0 = 0) (hg : g 0 = 1)
    (h0 : h 0 = 1) (hh : ∀ n, 0 < n → h n = partitionSum f g (univ : Finset (Fin n))) :
    egf h = (egf g).subst (egf f) :=
  sorry

/-- Corollary 5.1.6 (the exponential formula), (5.6): for `f 0 = 0`,
`∑_n h(n) xⁿ/n! = exp E_f(x)` with `h(n) = ∑_{π ∈ Π_n} f(#B_1) ⋯ f(#B_k)` (so `h(0) = 1`). -/
theorem egf_partitionSum_one_eq_exp_subst (f : ℕ → K) (hf : f 0 = 0) :
    egf (fun n => partitionSum f 1 (univ : Finset (Fin n))) = (exp K).subst (egf f) :=
  sorry

/-- Proposition 5.1.7, (5.7): if `E_h = exp E_f` with `f 0 = 0`, then for `n ≥ 0`,
`h(n + 1) = ∑_{k=0}^n (n choose k) h(k) f(n + 1 - k)`. -/
theorem apply_succ_eq_sum_of_egf_eq_exp_subst (f h : ℕ → K) (hf : f 0 = 0)
    (hfh : egf h = (exp K).subst (egf f)) (n : ℕ) :
    h (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : K) * h k * f (n + 1 - k) :=
  sorry

/-- Proposition 5.1.7, (5.8): if `E_h = exp E_f` with `f 0 = 0`, then for `n ≥ 0`,
`f(n + 1) = h(n + 1) - ∑_{k=1}^n (n choose k) h(k) f(n + 1 - k)`. -/
theorem apply_succ_eq_sub_sum_of_egf_eq_exp_subst (f h : ℕ → K) (hf : f 0 = 0)
    (hfh : egf h = (exp K).subst (egf f)) (n : ℕ) :
    f (n + 1) = h (n + 1) - ∑ k ∈ Icc 1 n, (n.choose k : K) * h k * f (n + 1 - k) :=
  sorry

/-- Corollary 5.1.8 (the compositional formula, permutation version), in the book's form:
`g(0) = 1`, `h(n)` given by (5.10) for `n > 0` and `h(0) = 1` (the book prints `h : ℙ → K`). -/
theorem egf_eq_subst_cycleSeries_of_permutationSum (f g h : ℕ → K) (hg : g 0 = 1)
    (hh : ∀ n, 0 < n → h n = permutationSum (α := Fin n) f g) (h0 : h 0 = 1) :
    egf h = (egf g).subst (cycleSeries f) :=
  sorry

/-- Corollary 5.1.9 (the exponential formula, permutation version): for
`h(n) = ∑_{π ∈ 𝔖_n} f(#C_1) ⋯ f(#C_k)` (`n > 0`) and `h(0) = 1`,
`E_h(x) = exp ∑_{n ≥ 1} f(n) xⁿ/n`. -/
theorem egf_eq_exp_cycleSeries_of_permutationSum (f h : ℕ → K)
    (hh : ∀ n, 0 < n → h n = permutationSum (α := Fin n) f 1) (h0 : h 0 = 1) :
    egf h = (exp K).subst (cycleSeries f) :=
  sorry

end

section

open Finset PowerSeries
variable {α : Type*} [DecidableEq α] {S : Finset α}

/-- (5.11), product form (Vol. 1, Example 3.10.4): for `σ ≤ π`, the map
`τ ↦ (inducedBlockPartition σ π τ B)_{B ∈ π}` is an order isomorphism
`[σ, π] ≃o ∏_{B ∈ π} Π({C ∈ σ : C ⊆ B})`. -/
theorem exists_orderIso_Icc_inducedBlockPartition (σ π : Finpartition S) (h : σ ≤ π) :
    ∃ e : Set.Icc σ π ≃o
        ∀ B : π.parts, Finpartition (univ : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}),
      ∀ τ : Set.Icc σ π, e τ = inducedBlockPartition σ π τ :=
  sorry

end

section

open Finset PowerSeries
variable {K : Type*} [CommRing K]

open Classical in
/-- The zeta function `ζ = (ζ_1, ζ_2, …)` is multiplicative with `ζ(n) = 1` (p. 7); in particular
multiplicative functions exist. -/
theorem isPartitionMultiplicativeWith_zeta :
    IsPartitionMultiplicativeWith (fun n => IncidenceAlgebra.zeta K (α := SetPartitionLattice n))
      (fun _ => 1) :=
  sorry

/-- Lemma 5.1.10: the convolution of two multiplicative functions is multiplicative, with function
`n ↦ (F * G)_n(0̂, 1̂)`. -/
theorem isPartitionMultiplicativeWith_mul (F G : PartitionIncidence K)
    (hF : IsPartitionMultiplicative F) (hG : IsPartitionMultiplicative G) :
    IsPartitionMultiplicativeWith (F * G) (fun n => (F * G) n ⊥ ⊤) :=
  sorry

/-- The identity `δ` of `∀ n, I(Π_n, K)` is multiplicative with `δ(n) = δ_{1n}` (p. 8). -/
theorem isPartitionMultiplicativeWith_one :
    IsPartitionMultiplicativeWith (1 : PartitionIncidence K) (fun n => if n = 1 then 1 else 0) :=
  sorry

end

section

open Finset PowerSeries
variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Theorem 5.1.11, first part: `φ` is a bijection from `M(Π)` onto `xK[[x]]`. -/
theorem bijOn_multiplicativeEGF :
    Set.BijOn (multiplicativeEGF (K := K)) (multiplicativeFunctions K)
      {P | constantCoeff P = 0} :=
  sorry

/-- Theorem 5.1.11, second part: `φ(FG) = E_G(E_F(x))` for multiplicative `F`, `G`. -/
theorem multiplicativeEGF_mul {F G : PartitionIncidence K} (hF : IsPartitionMultiplicative F)
    (hG : IsPartitionMultiplicative G) :
    multiplicativeEGF (F * G) = (multiplicativeEGF G).subst (multiplicativeEGF F) :=
  sorry

/-- Proposition 5.1.12: the inverse of an invertible multiplicative function is multiplicative. -/
theorem isPartitionMultiplicative_inv (u : (PartitionIncidence K)ˣ)
    (hu : IsPartitionMultiplicative (u : PartitionIncidence K)) :
    IsPartitionMultiplicative (↑u⁻¹ : PartitionIncidence K) :=
  sorry

end

section

open Finset

/-- Theorem 5.3.4, equation (5.47) (p. 29): for `1 ≤ k ≤ n`,
`∑_σ x₁^{deg 1} ⋯ xₙ^{deg n} = C(n - 1, k - 1) (x₁ + ⋯ + xₙ)^{n-k}` in `ℤ[x₁, …, xₙ]`, the sum over
the planted forests on `[n]` with `k` roots. -/
theorem sum_prod_X_pow_numChildren {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ σ : PlantedForest (Fin n) with #σ.roots = k, ∏ v, MvPolynomial.X v ^ σ.numChildren v =
      ((n - 1).choose (k - 1) : MvPolynomial (Fin n) ℤ) * (∑ v, MvPolynomial.X v) ^ (n - k) :=
  sorry

/-- Theorem 5.3.4 (p. 29): for `k ≥ 1` and `δ ∈ ℕⁿ` with `δ₁ + ⋯ + δₙ + k = n`, the number of
planted forests on `[n]` with ordered degree sequence `δ` is
`C(n - 1, k - 1) (n - k; δ₁, …, δₙ)`. -/
theorem card_numChildren_eq {k n : ℕ} (hk : 1 ≤ k) {δ : Fin n → ℕ} (hδ : ∑ i, δ i + k = n) :
    #{σ : PlantedForest (Fin n) | ∀ i, σ.numChildren i = δ i} =
      (n - 1).choose (k - 1) * Nat.multinomial univ δ :=
  sorry

open Classical in
/-- Corollary 5.3.5 (p. 30): let `rᵢ = 0` for all `i > m`, `k ≥ 1`, `∑_{i ≤ m} rᵢ = n` and
`∑_{i ≤ m} (i - 1) rᵢ = -k`. Then the number `M(r)` of planted forests on `[n]` of type `r` is
`C(n - 1, k - 1) (n - k)! / ∏_{i ≤ m} (i!)^{rᵢ} · (n; r₀, …, r_m)
= (k / n) C(n, k) (n - k)! / ∏_{i ≤ m} (i!)^{rᵢ} · (n; r₀, …, r_m)`. -/
theorem card_typeCount_eq {r : ℕ →₀ ℕ} {m n k : ℕ} (hm : ∀ i, m < i → r i = 0) (hk : 1 ≤ k)
    (hn : ∑ i ∈ range (m + 1), r i = n)
    (hr : ∑ i ∈ range (m + 1), ((i : ℤ) - 1) * r i = -k) :
    (#{σ : PlantedForest (Fin n) | ∀ i, σ.typeCount i = r i} : ℚ) =
        (n - 1).choose (k - 1) * (n - k).factorial /
          (∏ i ∈ range (m + 1), (i.factorial : ℚ) ^ r i) * Nat.multinomial (range (m + 1)) r ∧
      (#{σ : PlantedForest (Fin n) | ∀ i, σ.typeCount i = r i} : ℚ) =
        k / n * n.choose k * (n - k).factorial /
          (∏ i ∈ range (m + 1), (i.factorial : ℚ) ^ r i) * Nat.multinomial (range (m + 1)) r :=
  sorry

end

section

open Finset PowerSeries
variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- Proposition 5.3.1, equation (5.40): `R(x)^k / k! = ∑_{n ≥ 0} p_k(n) xⁿ / n!` for `k ≥ 1`
(EC2 p. 23). -/
theorem inv_factorial_smul_rootedTreeEGF_pow {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℚ)⁻¹ • rootedTreeEGF K ^ k = egf fun n => (numPlantedForests k n : K) :=
  sorry

/-- Proposition 5.3.1: `R(x) = x e^{R(x)}` (EC2 p. 23). -/
theorem rootedTreeEGF_eq_X_mul_exp :
    rootedTreeEGF K = X * (exp K).subst (rootedTreeEGF K) :=
  sorry

/-- Proposition 5.3.1, equation (5.39): `R(x)` is the compositional inverse of
`x e^{-x} = ∑_{n ≥ 0} (-1)ⁿ x^{n+1} / n!` (EC2 p. 23). -/
theorem isCompInverse_rootedTreeEGF :
    IsCompInverse (X * rescale (-1) (exp K)) (rootedTreeEGF K) :=
  sorry

end

section

open Finset PowerSeries

/-- Proposition 5.3.2: `p_S(n) = k n^{n-k-1}` for `n ≥ 1` and `S ⊆ [n]` with `#S = k`, with an
integer exponent (`1` when `n = k`, `0` when `k = 0`) (EC2 p. 25). -/
theorem numPlantedForestsWithRoots_eq {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    (numPlantedForestsWithRoots n S : ℚ) = #S * (n : ℚ) ^ ((n : ℤ) - #S - 1) :=
  sorry

/-- Proposition 5.3.2: `p_k(n) = k C(n, k) n^{n-k-1}` for `n ≥ 1`, with an integer exponent
(EC2 p. 25). -/
theorem numPlantedForests_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (numPlantedForests k n : ℚ) = k * n.choose k * (n : ℚ) ^ ((n : ℤ) - k - 1) :=
  sorry

/-- Proposition 5.3.2: `p_k(n) = C(n - 1, k - 1) n^{n-k}` for `n, k ≥ 1`, with an integer exponent
(EC2 p. 25). -/
theorem numPlantedForests_eq_choose_pred {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (numPlantedForests k n : ℚ) = (n - 1).choose (k - 1) * (n : ℚ) ^ ((n : ℤ) - k) :=
  sorry

/-- Proposition 5.3.2: `r(n) = n^{n-1}` for `n ≥ 1` (EC2 p. 25). -/
theorem numRootedTrees_eq {n : ℕ} (hn : 1 ≤ n) : numRootedTrees n = n ^ (n - 1) :=
  sorry

/-- Proposition 5.3.2 (Cayley's formula): `t(n) = n^{n-2}` for `n ≥ 1`, with an integer exponent
(EC2 p. 25). -/
theorem numFreeTrees_eq {n : ℕ} (hn : 1 ≤ n) : (numFreeTrees n : ℚ) = (n : ℚ) ^ ((n : ℤ) - 2) :=
  sorry

/-- Proposition 5.3.2: `p(n) = (n + 1)^{n-1}`, with an integer exponent (`p(0) = 1`)
(EC2 p. 25). -/
theorem numAllPlantedForests_eq (n : ℕ) :
    (numAllPlantedForests n : ℚ) = ((n : ℚ) + 1) ^ ((n : ℤ) - 1) :=
  sorry

end

section

open Finset
open scoped Computability

/-- Lemma 5.3.6: `𝓑*` is very pure; in particular it is freely generated by `𝓑` (p. 32). -/
theorem isVeryPure_lukasiewicz : IsVeryPure lukasiewicz :=
  sorry

/-- Lemma 5.3.7: a word `w ≠ 1` is a conjugate of some word of `𝓑*` iff `φ(w) < 0` (p. 32; the
book states it for every `w`, which is false for `w = 1`). -/
theorem mem_rotClosure_kstar_lukasiewicz_iff {w : List ℕ} (hw : w ≠ []) :
    w ∈ rotClosure lukasiewicz∗ ↔ lukWeight w < 0 :=
  sorry

/-- Lemma 5.3.9: `σ ↦ w(σ)` is a bijection from the set of plane forests onto `𝓑*` (p. 34). -/
theorem PlaneTree.bijOn_forestWord :
    Set.BijOn PlaneTree.forestWord Set.univ {w | w ∈ lukasiewicz∗} :=
  sorry

/-- Theorem 5.3.10: if `∑ rᵢ = n` and `∑ (1 - i) rᵢ = k ≥ 1`, the plane forests of type `r` form a
finite set with `(k / n) (n; r₀, r₁, …)` elements (p. 34). -/
theorem PlaneTree.ncard_forestTypeCount_eq {r : ℕ →₀ ℕ} {n k : ℕ} (hk : 1 ≤ k)
    (hn : r.sum (fun _ m => m) = n) (hr : r.sum (fun i m => (1 - (i : ℤ)) * m) = k) :
    {σ : PlaneForest | ∀ i, PlaneTree.forestTypeCount i σ = r i}.Finite ∧
      ({σ : PlaneForest | ∀ i, PlaneTree.forestTypeCount i σ = r i}.ncard : ℚ) =
        k / n * r.multinomial :=
  sorry

end

section

open PowerSeries
variable {K : Type*} [Field K]

/-- Mathlib's inverse `f.substInvOfIsUnit h` of a series `f` with `f(0) = 0` and `[x¹]f` a unit
is a compositional inverse of `f`. -/
theorem isCompInverse_substInvOfIsUnit {f : PowerSeries K} (hf : constantCoeff f = 0)
    (h : IsUnit (coeff 1 f)) : IsCompInverse f (f.substInvOfIsUnit h) :=
  sorry

/-- **Proposition 5.4.1(a).** A power series `f = a₁x + a₂x² + ⋯` has a compositional inverse if
and only if `a₁ ≠ 0`. -/
theorem exists_isCompInverse_iff {f : PowerSeries K} (hf : constantCoeff f = 0) :
    (∃ g, IsCompInverse f g) ↔ coeff 1 f ≠ 0 :=
  sorry

/-- **Proposition 5.4.1(b).** A compositional inverse is unique. -/
theorem IsCompInverse.eq {f g g' : PowerSeries K} (hg : IsCompInverse f g)
    (hg' : IsCompInverse f g') : g = g' :=
  sorry

/-- **Proposition 5.4.1(c).** If `f(0) = g(0) = 0` and `f(g(x)) = x` or `g(f(x)) = x`, then `g`
is the compositional inverse of `f`. -/
theorem isCompInverse_of_subst_eq_X {f g : PowerSeries K} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (h : f.subst g = X ∨ g.subst f = X) : IsCompInverse f g :=
  sorry

end

section

open PowerSeries
variable {K : Type*} [Field K]

/-- **Theorem 5.4.2 (the Lagrange inversion formula), (5.53).** Let `F = a₁x + a₂x² + ⋯` with
`a₁ ≠ 0`, char `K = 0`, and `k, n ∈ ℤ`. Then, in `K((x))`,
`n [xⁿ] F^{⟨-1⟩}(x)^k = k [x^{n-k}] (x/F(x))^n = k [x^{-k}] F(x)^{-n}`. -/
theorem lagrange_inversion [CharZero K] {F : PowerSeries K} (hF : constantCoeff F = 0)
    (ha : coeff 1 F ≠ 0) (k n : ℤ) :
    (n : K) * (HahnSeries.ofPowerSeries ℤ K (F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha)) ^
        k).coeff n =
        (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
          (n - k) ∧
      (k : K) * ((HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff
          (n - k) =
        (k : K) * (HahnSeries.ofPowerSeries ℤ K F ^ (-n)).coeff (-k) :=
  sorry

/-- For `G(0) ≠ 0` there is exactly one `f` with `f(0) = 0` and `f = x G(f)` (5.54). -/
theorem existsUnique_eq_X_mul_subst {G : PowerSeries K} (hG : constantCoeff G ≠ 0) :
    ∃! f : PowerSeries K, constantCoeff f = 0 ∧ f = X * G.subst f :=
  sorry

/-- **Theorem 5.4.2, (5.55).** If `G(0) ≠ 0`, `f(0) = 0` and `f = x G(f)`, then
`n [xⁿ] f^k = k [x^{n-k}] Gⁿ` for all `k, n ∈ ℤ` (char `K = 0`). -/
theorem lagrange_inversion_of_eq_X_mul_subst [CharZero K] {G f : PowerSeries K}
    (hG : constantCoeff G ≠ 0) (hf0 : constantCoeff f = 0) (hf : f = X * G.subst f) (k n : ℤ) :
    (n : K) * (HahnSeries.ofPowerSeries ℤ K f ^ k).coeff n =
      (k : K) * (HahnSeries.ofPowerSeries ℤ K G ^ n).coeff (n - k) :=
  sorry

/-- **Corollary 5.4.3, (5.64).** In the notation of Theorem 5.4.2, for every Laurent series `H`
and `n ∈ ℤ`, `n [xⁿ] H(F^{⟨-1⟩}(x)) = [x^{n-1}] H'(x) (x/F(x))^n`. -/
theorem lagrange_inversion_laurentSubst [CharZero K] {F : PowerSeries K}
    (hF : constantCoeff F = 0) (ha : coeff 1 F ≠ 0) (H : LaurentSeries K) (n : ℤ) :
    (n : K) * (laurentSubst (F.substInvOfIsUnit (isUnit_iff_ne_zero.mpr ha)) H).coeff n =
      (LaurentSeries.derivative K H *
        (HahnSeries.ofPowerSeries ℤ K X / HahnSeries.ofPowerSeries ℤ K F) ^ n).coeff (n - 1) :=
  sorry

/-- **Corollary 5.4.3, (5.65).** If `G(0) ≠ 0`, `f(0) = 0` and `f = x G(f)`, then for every
Laurent series `H` and `n ∈ ℤ`, `n [xⁿ] H(f(x)) = [x^{n-1}] H'(x) G(x)^n`. -/
theorem lagrange_inversion_laurentSubst_of_eq_X_mul_subst [CharZero K] {G f : PowerSeries K}
    (hG : constantCoeff G ≠ 0) (hf0 : constantCoeff f = 0) (hf : f = X * G.subst f)
    (H : LaurentSeries K) (n : ℤ) :
    (n : K) * (laurentSubst f H).coeff n =
      (LaurentSeries.derivative K H * HahnSeries.ofPowerSeries ℤ K G ^ n).coeff (n - 1) :=
  sorry

end

section

universe u
open Finset

/-- **Definition 5.5.1**: `Q₁, Q₂, …` is an exponential structure iff for every `n ≥ 1`: `Q n` has
a greatest element; every maximal chain of `Q n` has `n` elements; every upper interval `[π, t]`
(`t` greatest) is isomorphic to some `Π_k`; and for every minimal `ρ ≤ π` there are positive
`b₁, …, b_m` with `∑ bⱼ = n`, `[ρ, π] ≅ ∏ Π_{bⱼ}` and `Λ_π ≅ ∏ Q_{bⱼ}`. -/
theorem isExponentialStructure_iff (Q : ℕ → Type u) [∀ n, PartialOrder (Q n)] :
    IsExponentialStructure Q ↔
      (∀ n, 0 < n → ∃ t : Q n, ∀ x, x ≤ t) ∧
      (∀ n, 0 < n → ∀ c : Set (Q n), IsMaxChain (· ≤ ·) c → c.ncard = n) ∧
      (∀ n, 0 < n → ∀ π t : Q n, (∀ x, x ≤ t) →
        ∃ k, Nonempty (Set.Icc π t ≃o SetPartitionLattice k)) ∧
      ∀ n, 0 < n → ∀ π ρ : Q n, IsMin ρ → ρ ≤ π →
        ∃ (m : ℕ) (b : Fin m → ℕ), (∀ j, 0 < b j) ∧ ∑ j, b j = n ∧
          Nonempty (Set.Icc ρ π ≃o ((j : Fin m) → SetPartitionLattice (b j))) ∧
          Nonempty (Set.Iic π ≃o ((j : Fin m) → Q (b j))) :=
  sorry

end

section

open Finset PowerSeries
universe u
variable {Q : ℕ → Type u} [∀ n, PartialOrder (Q n)]

/-- Lemma 5.5.3 (p. 46), cleared of denominators: for `n ≥ 1` and a partition `λ` of `n` with
`aᵢ` parts equal to `i`, `#{π ∈ Q n : type π = λ} · ∏ᵢ (i!)^{aᵢ} aᵢ! M(i)^{aᵢ} = n! M(n)`. -/
theorem IsExponentialStructure.ncard_expType_mul_prod [∀ n, Finite (Q n)]
    (hQ : IsExponentialStructure Q) {n : ℕ} (hn : 0 < n) (μ : Nat.Partition n) :
    {π : Q n | expType π = μ}.ncard *
      ∏ i ∈ Icc 1 n, (i.factorial ^ μ.parts.count i * (μ.parts.count i).factorial *
        denomSeq Q i ^ μ.parts.count i) =
      n.factorial * denomSeq Q n :=
  sorry

end

section

open Finset PowerSeries
universe u
variable {Q : ℕ → Type u} [∀ n, PartialOrder (Q n)] [∀ n, Fintype (Q n)]

/-- Theorem 5.5.4 (p. 47), the compositional formula: if `g 0 = 1`, `h 0 = 1` and
`h n = ∑_{π ∈ Q n} f(1)^{a₁(π)} ⋯ f(n)^{aₙ(π)} g(|π|)` for `n ≥ 1`, then
`∑ h(n) xⁿ / (n! M(n)) = E_g(∑_{n ≥ 1} f(n) xⁿ / (n! M(n)))`. -/
theorem IsExponentialStructure.denomEGF_eq_subst (hQ : IsExponentialStructure Q) {K : Type*}
    [CommRing K] [Algebra ℚ K] (f g h : ℕ → K) (hg : g 0 = 1) (h0 : h 0 = 1)
    (hh : ∀ n, 0 < n →
      h n = ∑ π : Q n, ((expType π).parts.map f).prod * g (expRank π)) :
    denomEGF Q h = (egf g).subst (denomEGF Q fun n => if n = 0 then 0 else f n) :=
  sorry

/-- Corollary 5.5.5 (p. 48), the exponential formula: if `h 0 = 1` and
`h n = ∑_{π ∈ Q n} f(1)^{a₁(π)} ⋯ f(n)^{aₙ(π)}` for `n ≥ 1`, then
`∑ h(n) xⁿ / (n! M(n)) = exp(∑_{n ≥ 1} f(n) xⁿ / (n! M(n)))`. -/
theorem IsExponentialStructure.denomEGF_eq_exp_subst (hQ : IsExponentialStructure Q)
    {K : Type*} [CommRing K] [Algebra ℚ K] (f h : ℕ → K) (h0 : h 0 = 1)
    (hh : ∀ n, 0 < n → h n = ∑ π : Q n, ((expType π).parts.map f).prod) :
    denomEGF Q h = (PowerSeries.exp K).subst (denomEGF Q fun n => if n = 0 then 0 else f n) :=
  sorry

end

section

open Finset
universe u
variable {Q : ℕ → Type u} [∀ n, PartialOrder (Q n)] [∀ n, Finite (Q n)]

/-- The type is realized (p. 45): for `π ∈ Q n` (`n ≥ 1`) there are a minimal `ρ ≤ π` and
positive `b₁, …, b_m` with `∑ bⱼ = n`, listing the parts of `λ(π)`, such that
`[ρ, π] ≅ Π_{b₁} × ⋯ × Π_{b_m}` and `Λ_π ≅ Q_{b₁} × ⋯ × Q_{b_m}`. -/
theorem IsExponentialStructure.exists_realization_expType (hQ : IsExponentialStructure Q)
    {n : ℕ} (hn : 0 < n) (π : Q n) :
    ∃ (ρ : Q n) (m : ℕ) (b : Fin m → ℕ), IsMin ρ ∧ ρ ≤ π ∧ (∀ j, 0 < b j) ∧ ∑ j, b j = n ∧
      univ.val.map b = (expType π).parts ∧
      Nonempty (Set.Icc ρ π ≃o ((j : Fin m) → SetPartitionLattice (b j))) ∧
      Nonempty (Set.Iic π ≃o ((j : Fin m) → Q (b j))) :=
  sorry

/-- The upper interval of an element (p. 45): in an exponential structure, for `π ∈ Q n`
(`n ≥ 1`) and the greatest element `1̂` of `Q n`, `[π, 1̂] ≅ Π_{|π|}`. -/
theorem IsExponentialStructure.nonempty_orderIso_Icc_expRank (hQ : IsExponentialStructure Q)
    {n : ℕ} (hn : 0 < n) (π : Q n) {t : Q n} (ht : ∀ x, x ≤ t) :
    Nonempty (Set.Icc π t ≃o SetPartitionLattice (expRank π)) :=
  sorry

/-- Lemma (p. 45, the type is well defined): if `1̂` is the greatest element of `Q n`, `ρ ≤ π` is
minimal and `e : [ρ, 1̂] ≃o Π_n`, then the parts of `λ(π)` are the block sizes of `e(π)`. -/
theorem IsExponentialStructure.expType_parts_eq_map_card (hQ : IsExponentialStructure Q)
    {n : ℕ} (hn : 0 < n) (t : Q n) (ht : ∀ x, x ≤ t) (π ρ : Q n) (hρ : IsMin ρ) (hρπ : ρ ≤ π)
    (e : Set.Icc ρ t ≃o SetPartitionLattice n) :
    (expType π).parts = (e ⟨π, hρπ, ht π⟩).parts.val.map card :=
  sorry

end

section

open Finset

/-- Lemma (p. 45, uniqueness of the type): if `Π_{b₁} × ⋯ × Π_{b_m} ≅ Π_{c₁} × ⋯ × Π_{c_{m'}}`
for positive `bⱼ`, `cⱼ` with `∑ bⱼ = ∑ cⱼ`, then `{b₁, …, b_m} = {c₁, …, c_{m'}}`. -/
theorem multiset_map_eq_of_orderIso_pi_setPartitionLattice {m m' : ℕ} (b : Fin m → ℕ)
    (c : Fin m' → ℕ) (hb : ∀ j, 0 < b j) (hc : ∀ j, 0 < c j) (hsum : ∑ j, b j = ∑ j, c j)
    (e : ((j : Fin m) → SetPartitionLattice (b j)) ≃o ((j : Fin m') → SetPartitionLattice (c j))) :
    univ.val.map b = univ.val.map c :=
  sorry

/-- Example 5.5.2(d) (p. 46): for `r ≥ 1`, the posets `Q_n` of `r`-partitions of `[n]` form an
exponential structure. -/
theorem isExponentialStructure_rPartition {r : ℕ} (hr : 0 < r) :
    IsExponentialStructure (fun n => RPartition r (Fin n)) :=
  sorry

/-- The denominator sequence of `r`-partitions (Example 5.5.2(d), p. 46): `M(n) = n!^(r-1)` for
every `n`. -/
theorem denomSeq_rPartition {r : ℕ} (hr : 0 < r) (n : ℕ) :
    denomSeq (fun n => RPartition r (Fin n)) n = n.factorial ^ (r - 1) :=
  sorry

/-- The type of an `r`-partition (Example 5.5.2(d), p. 46): for `n ≥ 1` and any `j`, the parts of
the type `λ(π)` are the sizes of the blocks of the slice partition `π_j`. -/
theorem expType_rPartition {r n : ℕ} (hr : 0 < r) (hn : 0 < n) (π : RPartition r (Fin n))
    (j : Fin r) :
    (expType (Q := fun n => RPartition r (Fin n)) π).parts =
      (π.slicePartition j).val.map card :=
  sorry

end

section

open Finset PowerSeries

/-- Proposition 5.5.8 (p. 51): for `r ≥ 1`, in `ℚ[t₁, t₂, …][[x]]`,
`∑_{n ≥ 0} (∑_{a ∈ {0, …, n}ⁿ} h_r(a) t₁^{a₁} ⋯ tₙ^{aₙ}) xⁿ / n!² =
exp ∑_{n ≥ 1} f_r(n) tₙ xⁿ / n!²`. -/
theorem sqFactorialSeries_numByIrreducibleType_eq_exp {r : ℕ} (hr : 0 < r) :
    sqFactorialSeries (fun n => ∑ a ∈ Fintype.piFinset (fun _ : Fin n => range (n + 1)),
        (numByIrreducibleType n r a : MvPolynomial ℕ ℚ) *
          ∏ i : Fin n, MvPolynomial.X (i.1 + 1) ^ a i) =
      (PowerSeries.exp (MvPolynomial ℕ ℚ)).subst (sqFactorialSeries fun n =>
        if n = 0 then 0 else (numIrreducible n r : MvPolynomial ℕ ℚ) * MvPolynomial.X n) :=
  sorry

/-- Corollary 5.5.9(a) (p. 52): for `r ≥ 1`,
`∑_{n ≥ 0} H_n(r) xⁿ / n!² = exp ∑_{n ≥ 1} f_r(n) xⁿ / n!²`. -/
theorem sqFactorialSeries_magicCount_eq_exp {r : ℕ} (hr : 0 < r) :
    sqFactorialSeries (fun n => (magicCount n r : ℚ)) =
      (PowerSeries.exp ℚ).subst
        (sqFactorialSeries fun n => if n = 0 then 0 else (numIrreducible n r : ℚ)) :=
  sorry

/-- First equality of (5.79), Corollary 5.5.9(b) (p. 52): for `r ≥ 1`,
`∑_{n ≥ 0} H*(n, r) xⁿ / n!² = exp ∑_{n ≥ 2} f_r(n) xⁿ / n!²`. -/
theorem sqFactorialSeries_numLineSumNoEntryEq_eq_exp {r : ℕ} (hr : 0 < r) :
    sqFactorialSeries (fun n => (numLineSumNoEntryEq n r : ℚ)) =
      (PowerSeries.exp ℚ).subst
        (sqFactorialSeries fun n => if n < 2 then 0 else (numIrreducible n r : ℚ)) :=
  sorry

/-- Corollary 5.5.9(b), (5.79) (p. 52): for `r ≥ 1`,
`∑_{n ≥ 0} H*(n, r) xⁿ / n!² = e^{-x} ∑_{n ≥ 0} H_n(r) xⁿ / n!²`. -/
theorem sqFactorialSeries_numLineSumNoEntryEq_eq_exp_neg_mul {r : ℕ} (hr : 0 < r) :
    sqFactorialSeries (fun n => (numLineSumNoEntryEq n r : ℚ)) =
      (PowerSeries.exp ℚ).subst (-X : PowerSeries ℚ) *
        sqFactorialSeries (fun n => (magicCount n r : ℚ)) :=
  sorry

/-- Proposition 5.5.10, equation (5.80): in `ℚ[t₁, t₂, …][[x]]`,
`∑_n ∑_a h₂(a) t₁^{a₁} ⋯ tₙ^{aₙ} xⁿ / n!² = exp(t₁ x + ½ ∑_{n ≥ 2} tₙ xⁿ / n)`. -/
theorem sqFactorialSeries_numByIrreducibleType_two :
    sqFactorialSeries (fun n => ∑ a ∈ Fintype.piFinset (fun _ : Fin n => range (n + 1)),
        (numByIrreducibleType n 2 a : MvPolynomial ℕ ℚ) *
          ∏ i : Fin n, MvPolynomial.X (i.1 + 1) ^ a i) =
      (exp (MvPolynomial ℕ ℚ)).subst
        ((MvPolynomial.X 1 : MvPolynomial ℕ ℚ) • (X : PowerSeries (MvPolynomial ℕ ℚ)) +
          (1 / 2 : ℚ) •
          cycleSeries fun n => if 2 ≤ n then (MvPolynomial.X n : MvPolynomial ℕ ℚ) else 0) :=
  sorry

/-- Corollary 5.5.11, first identity of (5.81): `∑ H(n, 2) xⁿ / n!² = (1 - x)^{-1/2} e^{x/2}`. -/
theorem sqFactorialSeries_magicCount_two :
    sqFactorialSeries (fun n => (magicCount n 2 : ℚ)) =
      binomialPow (-1 / 2 : ℚ) (-X : PowerSeries ℚ) * rescale (1 / 2 : ℚ) (exp ℚ) :=
  sorry

/-- Corollary 5.5.11, second identity of (5.81): `∑ H*(n, 2) xⁿ / n!² = (1 - x)^{-1/2} e^{-x/2}`,
where `H*(n, 2)` counts the `A ∈ 𝓜(n, 2)` with no entry `2`. -/
theorem sqFactorialSeries_numLineSumNoEntryEq_two :
    sqFactorialSeries (fun n => (numLineSumNoEntryEq n 2 : ℚ)) =
      binomialPow (-1 / 2 : ℚ) (-X : PowerSeries ℚ) * rescale (-1 / 2 : ℚ) (exp ℚ) :=
  sorry

end

section

open Finset

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E)

/-- **Theorem 5.6.1** (p. 54). A digraph without isolated vertices is Eulerian if and only if it
is connected and balanced. -/
theorem isEulerian_iff_connected_and_isBalanced [Fintype E] (h : ∀ v, ¬ D.IsIsolated v) :
    D.IsEulerian ↔ D.Connected ∧ D.IsBalanced :=
  sorry

/-- Theorem 5.6.2, the BEST theorem, eq. (5.82) (p. 56): for a connected balanced digraph `D` and
an edge `e`, `ε(D, e) = τ(D, init e) ∏_u (outdeg u - 1)!`. -/
theorem numEulerianTours_eq [Fintype V] [Fintype E] (hc : D.Connected) (hb : D.IsBalanced)
    (e : E) :
    D.numEulerianTours e = D.numOrientedTrees (D.init e) * ∏ u, (D.outdeg u - 1).factorial :=
  sorry

/-- Corollary 5.6.3 (p. 57): for a connected balanced digraph `D`, the number `τ(D, v)` of
oriented spanning subtrees with root `v` does not depend on `v`. -/
theorem numOrientedTrees_eq_of_connected_of_isBalanced [Fintype E]
    (hc : D.Connected) (hb : D.IsBalanced) (v w : V) :
    D.numOrientedTrees v = D.numOrientedTrees w :=
  sorry

/-- Theorem 5.6.4, eq. (5.83) (p. 58): for a loopless finite digraph `D` and a vertex `v`,
`det L₀(D, v) = τ(D, v)`. -/
theorem det_reducedLap_of_isLoopless (R : Type*) [CommRing R] [Fintype V] [Fintype E]
    [DecidableEq V] (hl : D.IsLoopless) (v : V) :
    (D.reducedLap R v).det = D.numOrientedTrees v :=
  sorry

end FinDigraph

end

section

open Finset Polynomial

/-- Lemma 5.6.5 (pp. 58-59), the coefficient of `x`: if every row and every column of the
`(p + 1) × (p + 1)` matrix `M` over a commutative ring `K` sums to `0`, then for all `i, j` the
coefficient of `x` in `det(M - xI)` is `(-1)^(i+j+1) (p + 1) · det M₀`, where `M₀` is `M` with
the `i`-th row and the `j`-th column removed. -/
theorem coeff_one_det_map_C_sub_X_smul_one {K : Type*} [CommRing K] {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) K) (hrow : ∀ k, ∑ l, M k l = 0)
    (hcol : ∀ l, ∑ k, M k l = 0) (i j : Fin (p + 1)) :
    (M.map C - (X : K[X]) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K[X])).det.coeff 1 =
      (-1) ^ ((i : ℕ) + j + 1) * ((p + 1 : ℕ) : K) * (M.submatrix i.succAbove j.succAbove).det :=
  sorry

/-- Lemma 5.6.5 (p. 59), the constant term: if every row of the `(p + 1) × (p + 1)` matrix `M`
over a commutative ring sums to `0`, then the constant term of `det(M - xI)` is `0`. -/
theorem coeff_zero_det_map_C_sub_X_smul_one {K : Type*} [CommRing K] {p : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin (p + 1)) K) (hrow : ∀ k, ∑ l, M k l = 0) :
    (M.map C - (X : K[X]) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) K[X])).det.coeff 0 = 0 :=
  sorry

namespace FinDigraph

variable {V E : Type*} (D : FinDigraph V E) [Fintype V] [Fintype E] [DecidableEq V]

/-- Corollary 5.6.6 (p. 59): for a balanced digraph `D` with `p` vertices whose Laplacian has
the eigenvalues `μ₁, …, μ_p` with `μ_p = 0`, `τ(D, v) = (1/p) μ₁ ⋯ μ_{p-1}` for every vertex
`v`. -/
theorem IsBalanced.numOrientedTrees_eq_prod_complexEigenvalues {D : FinDigraph V E}
    (hD : D.IsBalanced) (v : V) :
    (D.numOrientedTrees v : ℂ) =
      1 / (Fintype.card V : ℂ) * ((complexEigenvalues (D.lapMatrix ℂ)).erase 0).prod :=
  sorry

/-- Corollary 5.6.7 (p. 59), the determinant form: for a connected balanced digraph `D`, an edge
`e` and any vertex `w`, `ε(D, e) = det L₀(D, w) · ∏_u (outdeg u - 1)!`. -/
theorem numEulerianTours_eq_det_reducedLap_mul {D : FinDigraph V E} (hc : D.Connected)
    (hD : D.IsBalanced) (e : E) (w : V) :
    (D.numEulerianTours e : ℤ) =
      (D.reducedLap ℤ w).det * ∏ u, ((D.outdeg u - 1).factorial : ℤ) :=
  sorry

/-- Corollary 5.6.7 (pp. 59-60), the eigenvalue form: for a connected balanced digraph `D` with
`p` vertices whose Laplacian has the eigenvalues `μ₁, …, μ_p` with `μ_p = 0`, and an edge `e`,
`ε(D, e) = (1/p) μ₁ ⋯ μ_{p-1} ∏_u (outdeg u - 1)!`. -/
theorem numEulerianTours_eq_prod_complexEigenvalues_mul {D : FinDigraph V E} (hc : D.Connected)
    (hD : D.IsBalanced) (e : E) :
    (D.numEulerianTours e : ℂ) =
      1 / (Fintype.card V : ℂ) * ((complexEigenvalues (D.lapMatrix ℂ)).erase 0).prod *
        ∏ u, ((D.outdeg u - 1).factorial : ℂ) :=
  sorry

end FinDigraph

end

section

open Finset

namespace FinGraph

variable {V E : Type*} (G : FinGraph V E)

/-- The Matrix-Tree Theorem, Theorem 5.6.8 (p. 60): for a finite connected graph `G` without
loops and any vertex `v`, `c(G) = det L₀`, where `L₀` is the Laplacian `L(G)` with the row and the
column of `v` removed. -/
theorem complexity_eq_det [Fintype V] [DecidableEq V] [Fintype E] (hG : G.Connected)
    (hl : G.IsLoopless) (v : V) :
    (G.complexity : ℤ) =
      ((G.lapMatrix ℤ).submatrix (Subtype.val : {u // u ≠ v} → V) Subtype.val).det :=
  sorry

/-- The Matrix-Tree Theorem in eigenvalue form, Theorem 5.6.8 (p. 60): for a finite connected
`p`-vertex graph `G` without loops, whose Laplacian has eigenvalues `μ₁, …, μ_p` with `μ_p = 0`,
`c(G) = (1/p) μ₁ ⋯ μ_{p-1}`. The product is that of the eigenvalue multiset of `L(G)` over `ℂ`
with one copy of `0` removed. -/
theorem complexity_eq_prod_eigenvalues [Fintype V] [DecidableEq V] [Fintype E]
    (hG : G.Connected) (hl : G.IsLoopless) :
    (G.complexity : ℂ) =
      (1 / (Fintype.card V : ℂ)) * ((complexEigenvalues (G.lapMatrix ℂ)).erase 0).prod :=
  sorry

end FinGraph

/-- The complete graph `K₂` on two vertices (one edge, no loop) is connected and loopless. -/
theorem FinGraph.connected_ofSimpleGraph_top_and_isLoopless :
    (FinGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).Connected ∧
      (FinGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).IsLoopless :=
  sorry

end

section

open Finset Polynomial

/-- The all-ones matrix (Example 5.6.9, p. 60): for a finite index set `V` with `p = |V|` and
`J` the `V × V` matrix with every entry `1` over a commutative ring `R`, the characteristic
polynomial of `J` is `det(xI - J) = x^p - p x^{p-1}` (the exponent `p - 1` read as `0` when
`p = 0`, where both sides are `1`). Over `ℂ`, `p ≥ 1`, its roots are `p` once and `0` exactly
`p - 1` times, the eigenvalues the book gives. -/
theorem charpoly_of_const_one (R : Type*) [CommRing R] (V : Type*) [Fintype V] [DecidableEq V] :
    (Matrix.of fun _ _ : V => (1 : R)).charpoly =
      X ^ Fintype.card V - (Fintype.card V : R[X]) * X ^ (Fintype.card V - 1) :=
  sorry

/-- The de Bruijn graph `D_n`, `n ≥ 1`, is balanced (p. 63). -/
theorem isBalanced_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) : (deBruijnDigraph n).IsBalanced :=
  sorry

/-- Lemma 5.6.13 (p. 63): for `n ≥ 1` and any two vertices `u, v` of the de Bruijn graph `D_n`
there is exactly one walk of length `n - 1` from `u` to `v`. -/
theorem existsUnique_isWalk_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) (u v : Fin (n - 1) → Bool) :
    ∃! γ : Fin (n - 1) → Fin n → Bool, (deBruijnDigraph n).IsWalk u v γ :=
  sorry

/-- The de Bruijn graph `D_n`, `n ≥ 1`, is connected (p. 63). -/
theorem connected_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) : (deBruijnDigraph n).Connected :=
  sorry

/-- Lemma 5.6.14 (p. 63): the characteristic polynomial of the Laplacian `L(D_n)` of the de
Bruijn graph, with integer entries, is `x (x - 2)^{2^{n-1}-1}`; that is, the eigenvalues of
`L(D_n)` are `0`, with multiplicity one, and `2`, with multiplicity `2^{n-1} - 1`. -/
theorem charpoly_lapMatrix_deBruijnDigraph {n : ℕ} (hn : 1 ≤ n) :
    ((deBruijnDigraph n).lapMatrix ℤ).charpoly = X * (X - 2) ^ (2 ^ (n - 1) - 1) :=
  sorry

/-- Example 5.6.12 (p. 63): for `n ≥ 1`, `β` is a bijection from the Eulerian tours of the de
Bruijn graph `D_n` (lists of edges with a first edge, not taken up to rotation) onto the binary
de Bruijn sequences of degree `n`. -/
theorem bijOn_deBruijnWordOfTour {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn deBruijnWordOfTour {l | (deBruijnDigraph n).IsEulerianTour l}
      {a | IsDeBruijnSeq n a} :=
  sorry

/-- For `n ≥ 1`, the number `B₀(n)` of de Bruijn sequences of degree `n` beginning with `n` zeros
is the number `ε(D_n, 0ⁿ)` of Eulerian tours of the de Bruijn graph `D_n` whose first edge is the
loop `0ⁿ` at the vertex `0^{n-1}` (proof of Corollary 5.6.15, p. 65). -/
theorem numDeBruijnZero_eq_numEulerianTours {n : ℕ} (hn : 1 ≤ n) :
    numDeBruijnZero n = (deBruijnDigraph n).numEulerianTours (fun _ => false) :=
  sorry

/-- Corollary 5.6.15, first sentence (p. 65): the number `B₀(n)` of binary de Bruijn sequences
of degree `n` beginning with `n` zeros is `2^{2^{n-1}-n}`. -/
theorem numDeBruijnZero_eq_two_pow {n : ℕ} (hn : 1 ≤ n) :
    numDeBruijnZero n = 2 ^ (2 ^ (n - 1) - n) :=
  sorry

/-- Corollary 5.6.15, second sentence (p. 65): the number `B(n)` of binary de Bruijn sequences
of degree `n` is `2^{2^{n-1}}`. -/
theorem numDeBruijn_eq_two_pow {n : ℕ} (hn : 1 ≤ n) : numDeBruijn n = 2 ^ 2 ^ (n - 1) :=
  sorry

end

section

open PowerSeries Polynomial

/-- **Definition 6.1.1** (6.2): a power series `η ∈ K[[x]]` is algebraic iff `P(x, η) = 0` for some
nonzero `P ∈ K[x][y]`, i.e. `P₀(x) + P₁(x)η + ⋯ + P_d(x)η^d = 0` with `P₀, …, P_d ∈ K[x]` not
all `0`. -/
theorem isAlgebraicSeries_iff {K : Type*} [Field K] (η : K⟦X⟧) :
    IsAlgebraicSeries η ↔ ∃ P : K[X][X], P ≠ 0 ∧ aeval η P = 0 :=
  sorry

/-- **Definition 6.1.1**: the degree of `η` is the least positive `d` such that some nonzero
`P ∈ K[x][y]` of degree at most `d` in `y` has `P(x, η) = 0` (`0` if there is none). -/
theorem algebraicDegree_def {K : Type*} [Field K] (η : K⟦X⟧) :
    algebraicDegree η =
      sInf {d : ℕ | 0 < d ∧ ∃ P : K[X][X], P ≠ 0 ∧ P.natDegree ≤ d ∧ aeval η P = 0} :=
  sorry

/-- **Definition 6.3.1**: the diagonal of `F = ∑ f(n₁, …, n_k) x₁^{n₁} ⋯ x_k^{n_k}` is
`diag F = ∑ₙ f(n, n, …, n) xⁿ`. -/
theorem coeff_diag {σ R : Type*} [CommSemiring R] [Finite σ] (F : MvPowerSeries σ R) (n : ℕ) :
    PowerSeries.coeff n (diag F) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => n) F :=
  sorry

end

section

open Matrix

/-- **Definition 6.5.1**: a formal series `S ∈ K⟨⟨X⟩⟩` in the alphabet `X` is a function
`S : X* → K` on the free monoid, `S = ∑_{w ∈ X*} ⟨S, w⟩ w`. -/
theorem ncPowerSeries_def (X K : Type*) : NCPowerSeries X K = (FreeMonoid X → K) :=
  sorry

/-- **Definition 6.5.2(a)**: the polynomials `K⟨X⟩` are the series with finitely many nonzero
coefficients. -/
theorem mem_polynomials_iff {X K : Type*} [CommRing K] (S : NCPowerSeries X K) :
    S ∈ NCPowerSeries.polynomials ↔ {w | NCPowerSeries.coeff w S ≠ 0}.Finite :=
  sorry

/-- **Definition 6.5.2(b)**: `S` is rational iff it lies in the smallest subalgebra `K_rat⟨⟨X⟩⟩`
of `K⟨⟨X⟩⟩` that contains `K⟨X⟩` and contains `S⁻¹` whenever it contains `S` and `S⁻¹` exists. -/
theorem NCPowerSeries.isRational_iff {X K : Type*} [CommRing K] (S : NCPowerSeries X K) :
    S.IsRational ↔
      S ∈ sInf {A : Subalgebra K (NCPowerSeries X K) | NCPowerSeries.polynomials ≤ A ∧
        ∀ T ∈ A, ∀ h : IsUnit T, ((h.unit⁻¹ : (NCPowerSeries X K)ˣ) : NCPowerSeries X K) ∈ A} :=
  sorry

/-- **Definition 6.5.3** (6.41): `S` is recognizable iff for some `n ≥ 1` there are a monoid
homomorphism `μ : X* → K^{n × n}`, a row vector `λ` and a column vector `γ` with
`⟨S, w⟩ = λ μ(w) γ` for every nonempty word `w`. -/
theorem NCPowerSeries.isRecognizable_iff {X K : Type*} [CommRing K] (S : NCPowerSeries X K) :
    S.IsRecognizable ↔
      ∃ (n : ℕ) (_ : 0 < n) (μ : FreeMonoid X →* Matrix (Fin n) (Fin n) K) (l g : Fin n → K),
        ∀ w, w ≠ 1 → NCPowerSeries.coeff w S = l ⬝ᵥ (μ w *ᵥ g) :=
  sorry

/-- **Definition 6.6.1**: the system `zᵢ = pᵢ`, `pᵢ ∈ K⟨X ∪ Z⟩`, is proper iff no `pᵢ` has a
constant term or a term `zⱼ`. -/
theorem isProperAlgebraicSystem_iff {X K ι : Type*} [CommRing K]
    (p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))) :
    IsProperAlgebraicSystem p ↔
      ∀ i, (p i).coeff 1 = 0 ∧ ∀ j, (p i).coeff (FreeMonoid.of (Sum.inr j)) = 0 :=
  sorry

/-- **Definition 6.6.4(a)**: `S ∈ K⟨⟨X⟩⟩` is algebraic iff `S - ⟨S, 1⟩` is a component of the
solution of a proper algebraic system `z₁ = p₁, …, zₙ = pₙ`. -/
theorem isAlgebraicNC_iff {X K : Type*} [CommRing K] (S : NCPowerSeries X K) :
    IsAlgebraicNC S ↔
      ∃ (n : ℕ) (p : Fin n → MonoidAlgebra K (FreeMonoid (X ⊕ Fin n)))
        (R : Fin n → NCPowerSeries X K) (i : Fin n), IsProperAlgebraicSystem p ∧
          IsAlgSystemSolution p R ∧
            R i = S - algebraMap K (NCPowerSeries X K) (NCPowerSeries.constantCoeff S) :=
  sorry

/-- **Definition 6.6.4(b)**: a language `L ⊆ X*` is rational (resp. algebraic) iff it is the
support `{w : ⟨S, w⟩ ≠ 0}` of a rational (resp. algebraic) series `S` over `K`. -/
theorem isRationalLanguage_iff_and_isAlgebraicLanguage_iff {X : Type*} (K : Type*) [CommRing K] :
    (∀ L : Language X, IsRationalLanguage K L ↔ ∃ S : NCPowerSeries X K, S.IsRational ∧
      ({l | NCPowerSeries.coeff (FreeMonoid.ofList l) S ≠ 0} : Language X) = L) ∧
    ∀ L : Language X, IsAlgebraicLanguage K L ↔ ∃ S : NCPowerSeries X K, IsAlgebraicNC S ∧
      ({l | NCPowerSeries.coeff (FreeMonoid.ofList l) S ≠ 0} : Language X) = L :=
  sorry

end

section

open PowerSeries Polynomial
open scoped RatFunc
variable {K : Type*} [Field K]

/-- The constant series `1` is algebraic; the hypothesis of Definition 6.1.1 is satisfiable. -/
theorem isAlgebraicSeries_one : IsAlgebraicSeries (1 : K⟦X⟧) :=
  sorry

/-- A power series `η ∈ K[[x]]` lies in `K_alg[[x]] = K_alg((x)) ∩ K[[x]]` if and only if it is
algebraic in the sense of Definition 6.1.1, i.e. `η` is algebraic (Definition 6.1.1) if and only if
it is algebraic over `K(x)` (p. 161, (6.4)). -/
theorem mem_algebraicSeries_iff (η : K⟦X⟧) : η ∈ algebraicSeries K ↔ IsAlgebraicSeries η :=
  sorry

/-- A Laurent series `η ∈ K((x))` satisfies a nontrivial polynomial equation with coefficients in
`K[x]` if and only if it is algebraic over `K(x)` (p. 161, "The same is true for `η ∈ K((x))`"). -/
theorem isAlgebraic_polynomial_iff_ratFunc (η : LaurentSeries K) :
    IsAlgebraic K[X] η ↔ IsAlgebraic (RatFunc K) η :=
  sorry

/-- The degree of an algebraic power series `η` (Definition 6.1.1) is its degree `deg_{K(x)} η`
over `K(x)`, the degree of the minimal polynomial of `η` over `K(x)`, and it is also the dimension
of the field `K(x, η)` as a `K(x)`-vector space (p. 160). -/
theorem algebraicDegree_eq_finrank {η : K⟦X⟧} (h : IsAlgebraicSeries η) :
    algebraicDegree η = (minpoly (RatFunc K) (η : LaurentSeries K)).natDegree ∧
      algebraicDegree η =
        Module.finrank (RatFunc K)
          (IntermediateField.adjoin (RatFunc K) {(η : LaurentSeries K)}) :=
  sorry

end

section

open PowerSeries Polynomial
open scoped RatFunc
variable {K : Type*} [Field K]

/-- Proposition 6.1.6, first conclusion (p. 162): let `K` be algebraically closed of
characteristic zero and `P ∈ K((x))[y]` irreducible of degree `d`. If `η ∈ K^fra((x))` satisfies
`P(η) = 0`, then the least `N ≥ 1` such that `η = ∑_{n ≥ n₀} aₙ x^{n/N}` (i.e. `η ∈ K((x^{1/N}))`)
is `d`. -/
theorem isLeast_denom_of_irreducible [IsAlgClosed K] [CharZero K] {P : (LaurentSeries K)[X]}
    (hP : Irreducible P) {η : PuiseuxSeries K} (hη : aeval η P = 0) :
    IsLeast {N : ℕ | ∃ hN : 0 < N, η ∈ Set.range (laurentToPuiseux K ⟨N, hN⟩)} P.natDegree :=
  sorry

/-- Proposition 6.1.6, second conclusion (p. 162): let `K` be algebraically closed of
characteristic zero, `P ∈ K((x))[y]` irreducible of degree `d`, and `η = ∑_{n ≥ n₀} aₙ x^{n/d}`
(the image of `η' = ∑ aₙ xⁿ ∈ K((x))`) a root of `P`. Then for every primitive `d`-th root of
unity `ζ ∈ K`, the `d` conjugates of `η` (the roots of `P` in `K^fra((x))`, with multiplicity) are
`ηⱼ = ∑_{n ≥ n₀} aₙ ζ^{jn} x^{n/d}`, `0 ≤ j < d`. -/
theorem conjugates_eq_of_irreducible [IsAlgClosed K] [CharZero K] {P : (LaurentSeries K)[X]}
    (hP : Irreducible P) {d : ℕ+} (hd : P.natDegree = d) (η' : LaurentSeries K)
    (hη : aeval (laurentToPuiseux K d η') P = 0) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    conjugates P =
      (Multiset.range d).map fun j => laurentToPuiseux K d (laurentRescale (ζ ^ j) η') :=
  sorry

/-- Corollary 6.1.7 (pp. 163-164): for `K` algebraically closed of characteristic zero and
`η ∈ K^fra((x))` algebraic of degree `d` over `K(x)`, there are positive `c₁ + ⋯ + c_r = d` and
`η'ⱼ = ∑ a_{j,n} xⁿ ∈ K((x))` such that, for any primitive `cⱼ`-th roots of unity `ζ_{cⱼ}`, the
`d` conjugates of `η` over `K(x)` (with multiplicity) are the series
`∑_{n ≥ n₀} a_{j,n} ζ_{cⱼ}^{kn} x^{n/cⱼ}`, `1 ≤ j ≤ r`, `0 ≤ k < cⱼ`. -/
theorem exists_conjugates_eq_sum [IsAlgClosed K] [CharZero K] {η : PuiseuxSeries K} {d : ℕ}
    (hη : IsAlgebraic (RatFunc K) η) (hd : (minpoly (RatFunc K) η).natDegree = d) :
    ∃ (r : ℕ) (c : Fin r → ℕ+) (η' : Fin r → LaurentSeries K), ∑ j, (c j : ℕ) = d ∧
      ∀ ζ : Fin r → K, (∀ j, IsPrimitiveRoot (ζ j) (c j)) →
        ((minpoly (RatFunc K) η).map (algebraMap (RatFunc K) (PuiseuxSeries K))).roots =
          ∑ j, (Multiset.range (c j)).map fun k =>
            laurentToPuiseux K (c j) (laurentRescale (ζ j ^ k) (η' j)) :=
  sorry

open Classical in
/-- Proposition 6.1.8 (p. 164), in the book's general form "(or even `K^fra[[x]]`)": for `K`
algebraically closed of characteristic zero and `P(y) = F₀ + F₁ y + ⋯ + F_d y^d` with every
`Fᵢ ∈ K^fra[[x]]` and some `F_j(0) ≠ 0`, the number of roots of `P` in `K^fra((x))` that are
fractional power series, counted with multiplicity, is `max {j : F_j(0) ≠ 0}`. -/
theorem isGreatest_countP_isFracPowerSeries_roots [IsAlgClosed K] [CharZero K]
    (P : (PuiseuxSeries K)[X]) (hP : ∀ i, IsFracPowerSeries (P.coeff i))
    (h0 : ∃ j, ((P.coeff j : PuiseuxSeries K) : HahnSeries ℚ K).coeff 0 ≠ 0) :
    IsGreatest {j | ((P.coeff j : PuiseuxSeries K) : HahnSeries ℚ K).coeff 0 ≠ 0}
      (P.roots.countP IsFracPowerSeries) :=
  sorry

end

section

open PowerSeries Polynomial
open scoped RatFunc

/-- Proposition 6.1.9 (p. 165). Let `K` be algebraically closed of characteristic zero and
`P(y) = F₀(x) + F₁(x) y + ⋯ + F_d(x) y^d` with every `Fⱼ ∈ K[[x]]` and `F_d(0) ≠ 0`. If
`disc(P(y))|_{x=0} ≠ 0` (6.8), then every root of `P(y)` in `K^fra((x))` is an ordinary power
series. -/
theorem exists_eq_powerSeriesToPuiseux_of_mem_roots {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] (P : K⟦X⟧[X]) (hlead : constantCoeff P.leadingCoeff ≠ 0)
    (hdisc : constantCoeff P.discr ≠ 0) :
    ∀ η ∈ (P.map (powerSeriesToPuiseux K)).roots, ∃ f : K⟦X⟧, powerSeriesToPuiseux K f = η :=
  sorry

end

section

open PowerSeries Polynomial
open scoped RatFunc
variable {K : Type*} [Field K]

/-- **Proposition 6.1.12** (p. 168), for any field `K`. Let `y = ∑_α c_α(x) x₁^{α₁} ⋯ x_k^{α_k}` be
a Laurent series in `x₁, …, x_k` with coefficients in `K(x)` (6.13) such that `f(1, …, 1)` is well
defined and equal to `z ∈ K((x))`, and suppose `y` is algebraic over `K(x)(x₁, …, x_k)`: there is a
nonzero polynomial `P` with coefficients in `K(x)[x₁, …, x_k]` with `P(y) = 0`. Then
`z = f(1, …, 1)` is algebraic over `K(x)`. -/
theorem isAlgebraic_of_hasEvalOne {k : ℕ} {y : HahnSeries (Fin k → ℤ) (RatFunc K)}
    {z : LaurentSeries K} (hz : HasEvalOne y z)
    (hy : ∃ P : (MvPolynomial (Fin k) (RatFunc K))[X], P ≠ 0 ∧
      P.eval₂ (mvPolynomialToLaurent K k) y = 0) :
    IsAlgebraic (RatFunc K) z :=
  sorry

/-- The hypotheses of Proposition 6.1.12 can hold: `y = 0` is algebraic (it is a root of `P = X`)
and `f(1, …, 1) = 0` is well defined. -/
theorem exists_hasEvalOne_isAlgebraic (k : ℕ) :
    ∃ (y : HahnSeries (Fin k → ℤ) (RatFunc K)) (z : LaurentSeries K), HasEvalOne y z ∧
      ∃ P : (MvPolynomial (Fin k) (RatFunc K))[X], P ≠ 0 ∧
        P.eval₂ (mvPolynomialToLaurent K k) y = 0 :=
  sorry

/-- Proposition 6.1.12 for multivariate power series (the form used in the proof of Theorem 6.7.1,
p. 210). Let `σ` be a finite set of variables and `y ∈ K(x)[[σ]]` a power series with coefficients
in `K(x)` that is algebraic over `K(x)[σ]`. If the family of the coefficients of `y`, regarded as
Laurent series in `x`, is summable (so that `y` evaluated at all variables equal to `1` is well
defined), then its sum is algebraic over `K(x)`. -/
theorem isAlgebraic_hsum_of_mvPowerSeries {σ : Type*} [Finite σ]
    {y : MvPowerSeries σ (RatFunc K)} (hy : IsAlgebraic (MvPolynomial σ (RatFunc K)) y)
    (F : HahnSeries.SummableFamily ℤ K (σ →₀ ℕ))
    (hF : ∀ α, F α = ((MvPowerSeries.coeff α y : RatFunc K) : LaurentSeries K)) :
    IsAlgebraic (RatFunc K) F.hsum :=
  sorry

end

section

open PowerSeries Polynomial
open scoped RatFunc
variable {K : Type*} [Field K]

/-- (6.11)-(6.12), p. 167: over a field of characteristic `0`, the derivative `u'` of an algebraic
series `u` lies in the field `K(x, u)` generated by `u` over `K(x)` inside `K((x))`. -/
theorem IsAlgebraicSeries.derivative_mem_adjoin [CharZero K] {u : K⟦X⟧}
    (hu : IsAlgebraicSeries u) :
    ((d⁄dX K u : K⟦X⟧) : LaurentSeries K) ∈
      IntermediateField.adjoin (RatFunc K) {(u : LaurentSeries K)} :=
  sorry

/-- **Proposition 6.1.11** (p. 167). Let `K` be a field of characteristic `0`. If `u ∈ K[[x]]` is
algebraic and `v ∈ K[[x]]` is rational, then the Hadamard product `u ∗ v` is algebraic. -/
theorem IsAlgebraicSeries.hadamardProd [CharZero K] {u v : K⟦X⟧} (hu : IsAlgebraicSeries u)
    (hv : IsRationalSeries v) : IsAlgebraicSeries (EnumerativeCombinatorics.hadamardProd u v) :=
  sorry

end

section

open PowerSeries Polynomial
open scoped RatFunc
variable (K : Type*) [Field K]

/-- Proposition 6.1.4: for any field `K`, the field `K^fra((x))` is an algebraic extension of
`K((x))`. -/
theorem puiseuxSeries_isAlgebraic : Algebra.IsAlgebraic (LaurentSeries K) (PuiseuxSeries K) :=
  sorry

/-- Theorem 6.1.5 (Puiseux's theorem): if `K` is an algebraically closed field of characteristic
zero, then the field `K^fra((x))` of fractional series is algebraically closed. -/
theorem puiseuxSeries_isAlgClosed [IsAlgClosed K] [CharZero K] :
    IsAlgClosed (PuiseuxSeries K) :=
  sorry

/-- Theorem 6.1.5, second conclusion: if `K` is an algebraically closed field of characteristic
zero, then `K^fra((x))` is an algebraic closure of `K((x))`. -/
theorem puiseuxSeries_isAlgClosure [IsAlgClosed K] [CharZero K] :
    IsAlgClosure (LaurentSeries K) (PuiseuxSeries K) :=
  sorry

end

section

/-- The Catalan numbers (p. 172): `C_n = (1/(2n + 1)) C(2n + 1, n) = (1/(n + 1)) C(2n, n)`. -/
theorem catalan_eq_choose_div (n : ℕ) :
    (catalan n : ℚ) = ((2 * n + 1).choose n : ℚ) / (2 * n + 1) ∧
      (catalan n : ℚ) = ((2 * n).choose n : ℚ) / (n + 1) :=
  sorry

/-- Corollary 6.2.3(i): `C_n` counts the plane binary trees with `n + 1` endpoints, and also the
plane binary trees with `2n + 1` vertices. -/
theorem numSTrees_two_catalan (n : ℕ) :
    numSTrees {2} (n + 1) (2 * n + 1) = catalan n ∧
      numSTreesOfVertices {2} (2 * n + 1) = catalan n :=
  sorry

/-- Corollary 6.2.3(ii): `C_n` counts the ballot sequences of length `2n`. -/
theorem ncard_ballotSeqs (n : ℕ) : (ballotSeqs n).ncard = catalan n :=
  sorry

/-- Corollary 6.2.3(iii): `C_n` counts the ways to parenthesize a string of length `n + 1` subject
to a nonassociative binary operation. -/
theorem ncard_binaryBracketings (n : ℕ) :
    {w | IsSBracketing {2} w ∧ w.count .x = n + 1}.ncard = catalan n :=
  sorry

/-- Corollary 6.2.3(iv): `C_n` counts the Dyck paths from `(0, 0)` to `(2n, 0)`. -/
theorem ncard_dyckPaths (n : ℕ) : (dyckPaths n).ncard = catalan n :=
  sorry

/-- Corollary 6.2.3(v): `C_n` counts the lattice paths from `(0, 0)` to `(n, n)` with steps
`(1, 0)` and `(0, 1)` that never pass above the line `y = x`. -/
theorem ncard_lowerDiagPaths (n : ℕ) :
    {p : List (ℤ × ℤ) | (∀ s ∈ p, s = (1, 0) ∨ s = (0, 1)) ∧ p.sum = ((n : ℤ), (n : ℤ)) ∧
      ∀ j, (p.take j).sum.2 ≤ (p.take j).sum.1}.ncard = catalan n :=
  sorry

end

section

/-- Proposition 6.2.1, (vi)↔(i): for `S ⊆ ℙ`, `n, m ∈ ℙ` and `(n, m) ≠ (1, 1)` there is a
bijection from the dissections of a convex `(m + 1)`-gon into `n - m` regions, each a `k`-gon
with `k - 1 ∈ S`, onto the plane `S`-trees with `n` vertices and `m` endpoints. -/
theorem exists_bijOn_sDissections_sTrees {S : Set ℕ} {n m : ℕ} (hS : 0 ∉ S) (hn : 1 ≤ n)
    (hm : 1 ≤ m) (h11 : (n, m) ≠ (1, 1)) :
    ∃ f : Finset (ℕ × ℕ) × (ℕ × ℕ →₀ ℕ) → PlaneTree,
      Set.BijOn f (sDissections S n m) (sTrees S n m) :=
  sorry

/-- Corollary 6.2.3(vi): for `n ≥ 1`, the Catalan number `C_n` counts the triangulations of a
convex `(n + 2)`-gon. -/
theorem ncard_polygonTriangulations {n : ℕ} (hn : 1 ≤ n) :
    (polygonTriangulations n).ncard = catalan n :=
  sorry

end

section

variable {S : Set ℕ} {n m : ℕ}

/-- Proposition 6.2.1, (i)↔(ii): for `n, m ∈ ℙ` there is a bijection from the plane `S`-trees
with `n` vertices and `m` endpoints onto the step sequences of class (ii). (The book's `S ⊆ ℙ` is
not needed.) -/
theorem exists_bijOn_sTrees_stepSeqs (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ f : PlaneTree → List ℤ, Set.BijOn f (sTrees S n m) (stepSeqs S n m) :=
  sorry

/-- Proposition 6.2.1, (i)↔(iii): for `S ⊆ ℙ` and `n, m ∈ ℙ` there is a bijection from the plane
`S`-trees with `n` vertices and `m` endpoints onto the bracketings of a word of length `m` subject
to `n - m` operations of arities in `S`. -/
theorem exists_bijOn_sTrees_sBracketings (hS : 0 ∉ S) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ f : PlaneTree → List BracketLetter, Set.BijOn f (sTrees S n m) (sBracketings S n m) :=
  sorry

/-- Proposition 6.2.1, (ii)↔(iv): for `n ∈ ℙ` there is a bijection from the step sequences of
class (ii) onto the lattice paths of class (iv). (The book's `S ⊆ ℙ` and `m ∈ ℙ` are not
needed.) -/
theorem exists_bijOn_stepSeqs_lukPaths (hn : 1 ≤ n) :
    ∃ f : List ℤ → List (ℤ × ℤ), Set.BijOn f (stepSeqs S n m) (lukPaths S n m) :=
  sorry

/-- Proposition 6.2.1, (iv)↔(v): for `S ⊆ ℙ` and `n, m ∈ ℙ` there is a bijection from the lattice
paths of class (iv) onto the lattice paths of class (v). -/
theorem exists_bijOn_lukPaths_diagPaths (hS : 0 ∉ S) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ f : List (ℤ × ℤ) → List (ℤ × ℤ), Set.BijOn f (lukPaths S n m) (diagPaths S n m) :=
  sorry

/-- There are finitely many plane trees with `n` vertices (used silently on p. 172). -/
theorem PlaneTree.finite_setOf_numVertices_eq (n : ℕ) :
    {τ : PlaneTree | τ.numVertices = n}.Finite :=
  sorry

/-- Proposition 6.2.2, first case: for `k ≥ 1` and `j ≥ 0`, with `n = kj + 1` and
`m = (k - 1)j + 1`, `T_k(m, n) = (1/n) C(n, j)`. -/
theorem numSTrees_singleton (k j : ℕ) (hk : 1 ≤ k) :
    (numSTrees {k} ((k - 1) * j + 1) (k * j + 1) : ℚ) =
      ((k * j + 1).choose j : ℚ) / (k * j + 1 : ℕ) :=
  sorry

/-- Proposition 6.2.2, second case: for `k ≥ 1`, `T_k(m, n) = 0` unless `n = kj + 1` and
`m = (k - 1)j + 1` for some `j ≥ 0`. -/
theorem numSTrees_singleton_eq_zero (k m n : ℕ) (hk : 1 ≤ k)
    (h : ¬ ∃ j, n = k * j + 1 ∧ m = (k - 1) * j + 1) : numSTrees {k} m n = 0 :=
  sorry

end

section

/-- Proposition 6.2.4, (6.15): for `S ⊆ ℙ`, `u = tx + x ∑_{j ∈ S} u^j`. -/
theorem treeBivariateGF_eq (R : Type*) [CommRing R] {S : Set ℕ} (hS : 0 ∉ S) :
    treeBivariateGF R S = MvPowerSeries.X 0 * MvPowerSeries.X 1 +
      MvPowerSeries.X 1 * (charSeries R S).subst (treeBivariateGF R S) :=
  sorry

end

section

open PowerSeries
open scoped RatFunc
variable {K : Type*} [Field K]

/-- **Example 6.3.2.** For `F(s, t) = 1/(1 - s - t)`, `diag F = ∑ₙ C(2n, n) xⁿ`. -/
theorem diag_inv_one_sub_X_sub_X :
    diag ((1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)⁻¹) =
      PowerSeries.mk fun n => (n.centralBinom : K) :=
  sorry

/-- **Theorem 6.3.3.** Let `K` be a field and `F(s, t) ∈ K[[s, t]] ∩ K(s, t)`, i.e. `F` is a
power series in `s` and `t` that represents a rational function. Then `diag F` is algebraic. -/
theorem isAlgebraicSeries_diag {F : MvPowerSeries (Fin 2) K} (hF : IsRationalMvSeries F) :
    IsAlgebraicSeries (diag F) :=
  sorry

end

section

/-- For every `S ⊆ ℕ × ℕ`, the set of `S`-paths of length `l` from `(0, 0)` to `(m, n)` is
finite (p. 184), so that `N_S(m, n; l)` counts it. -/
theorem setOf_paths_finite (S : Set (ℕ × ℕ)) (m n l : ℕ) :
    {σ : Fin l → ℕ × ℕ | (∀ i, σ i ∈ S) ∧ ∑ i, σ i = (m, n)}.Finite :=
  sorry

/-- **Proposition 6.3.7**, first part. For every `S ⊆ ℕ × ℕ`,
`F_S(s, t; z) = 1 / (1 - z ∑_{(i,j) ∈ S} sⁱ tʲ)`. -/
theorem pathGF_mul_one_sub (S : Set (ℕ × ℕ)) :
    pathGF S * (1 - MvPowerSeries.X 2 * setGF {v : Fin 3 → ℕ | v 2 = 0 ∧ (v 0, v 1) ∈ S}) =
      1 :=
  sorry

/-- **Proposition 6.3.7**, second part. If `S ⊆ ℕ × ℕ` and `(0, 0) ∉ S`, then
`G_S(s, t) = 1 / (1 - ∑_{(i,j) ∈ S} sⁱ tʲ)`. -/
theorem pathTotalGF_mul_one_sub {S : Set (ℕ × ℕ)} (h00 : (0, 0) ∉ S) :
    pathTotalGF S * (1 - setGF {v : Fin 2 → ℕ | (v 0, v 1) ∈ S}) = 1 :=
  sorry

end

section

variable {σ K : Type*} [Field K]

/-- A power series `F ∈ K[[x₁, …, x_k]]` lies in `K(x₁, …, x_k)` if and only if `F = P/Q` for
polynomials `P`, `Q` with `Q(0, …, 0) ≠ 0` (EC1, Exercise 4.2(b); used on pp. 179 and 211). -/
theorem isRationalMvSeries_iff_exists_constantCoeff_ne_zero [Finite σ]
    (F : MvPowerSeries σ K) :
    IsRationalMvSeries F ↔ ∃ P Q : MvPolynomial σ K,
      MvPolynomial.constantCoeff Q ≠ 0 ∧ F * (Q : MvPowerSeries σ K) = P :=
  sorry

/-- The series `F(s, t) = 1/(1 - s - t)` of Example 6.3.2 is rational: the hypothesis of
Theorem 6.3.3 is satisfiable. -/
theorem isRationalMvSeries_inv_one_sub_X_sub_X :
    IsRationalMvSeries
      ((1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)⁻¹) :=
  sorry

end

section

open PowerSeries Polynomial
open scoped RatFunc
variable {K : Type*} [Field K]

/-- **Theorem 6.4.6.** An algebraic series `u ∈ K[[x]]` is D-finite. -/
theorem IsAlgebraicSeries.isDFinite {u : K⟦X⟧} (hu : IsAlgebraicSeries u) : IsDFinite u :=
  sorry

/-- **Theorem 6.4.6** (order `d`). If `u ∈ K[[x]]` is algebraic of degree `d`, then `u`
satisfies an equation `p_d u⁽ᵈ⁾ + ⋯ + p₁u' + p₀u = 0` (6.31) with `pᵢ ∈ K[x]` and `p_d ≠ 0`. -/
theorem IsAlgebraicSeries.exists_eq_zero_order_algebraicDegree {u : K⟦X⟧}
    (hu : IsAlgebraicSeries u) :
    ∃ p : Fin (algebraicDegree u + 1) → K[X], p (Fin.last _) ≠ 0 ∧
      ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u = 0 :=
  sorry

/-- **Theorem 6.4.6** (order `d - 1`). If `u ∈ K[[x]]` is algebraic of degree `d = m + 1`, then
`u` satisfies an equation `q_m u⁽ᵐ⁾ + ⋯ + q₁u' + q₀u = q` (6.32) with `qᵢ, q ∈ K[x]` and
`q_m ≠ 0`. -/
theorem IsAlgebraicSeries.exists_eq_polynomial_order_algebraicDegree_sub_one {u : K⟦X⟧}
    (hu : IsAlgebraicSeries u) {m : ℕ} (hm : algebraicDegree u = m + 1) :
    ∃ (q : Fin (m + 1) → K[X]) (r : K[X]), q (Fin.last m) ≠ 0 ∧
      ∑ i, (q i : K⟦X⟧) * (d⁄dX K)^[i] u = (r : K⟦X⟧) :=
  sorry

/-- **Theorem 6.4.10.** If `u ∈ K[[x]]` is D-finite and `v ∈ K[[x]]` is algebraic with
`v(0) = 0`, then `u(v(x))` is D-finite. -/
theorem IsDFinite.subst {u v : K⟦X⟧} (hu : IsDFinite u) (hv : IsAlgebraicSeries v)
    (hv0 : constantCoeff v = 0) : IsDFinite (PowerSeries.subst v u) :=
  sorry

/-- `v = x` is algebraic (`P = y - x`) with `v(0) = 0`: the hypotheses on `v` in
Theorem 6.4.10, and the hypothesis of Theorem 6.4.6, can hold. -/
theorem isAlgebraicSeries_X_and_constantCoeff_X :
    IsAlgebraicSeries (X : K⟦X⟧) ∧ constantCoeff (X : K⟦X⟧) = 0 :=
  sorry

end

section

open PowerSeries Polynomial Filter
open scoped RatFunc
variable {K : Type*} [Field K]

/-- **Proposition 6.4.1.** For `u ∈ K[[x]]` the following are equivalent:
(i) `dim_{K(x)} (K(x)u + K(x)u' + K(x)u'' + ⋯) < ∞`;
(ii) there are `p₀, …, p_d ∈ K[x]`, `p_d ≠ 0`, with `p_d u⁽ᵈ⁾ + ⋯ + p₁u' + p₀u = 0` (6.31);
(iii) there are `q₀, …, q_m, q ∈ K[x]`, `q_m ≠ 0`, with `q_m u⁽ᵐ⁾ + ⋯ + q₁u' + q₀u = q` (6.32). -/
theorem tfae_isDFinite (u : K⟦X⟧) : List.TFAE
    [ FiniteDimensional (RatFunc K) (derivSpan u),
      ∃ (d : ℕ) (p : Fin (d + 1) → K[X]), p (Fin.last d) ≠ 0 ∧
        ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u = 0,
      ∃ (m : ℕ) (q : Fin (m + 1) → K[X]) (r : K[X]), q (Fin.last m) ≠ 0 ∧
        ∑ i, (q i : K⟦X⟧) * (d⁄dX K)^[i] u = (r : K⟦X⟧) ] :=
  sorry

/-- **Proposition 6.4.3.** The power series `u = ∑_{n ≥ 0} f(n)xⁿ ∈ K[[x]]` is D-finite if and
only if `f` is P-recursive. -/
theorem isDFinite_mk_iff_isPRecursive (f : ℕ → K) :
    IsDFinite (PowerSeries.mk f) ↔ IsPRecursive f :=
  sorry

/-- **Proposition 6.4.5.** If `f : ℕ → K` is P-recursive and `g : ℕ → K` satisfies
`f(n) = g(n)` for all `n` sufficiently large, then `g` is P-recursive. -/
theorem IsPRecursive.of_eventuallyEq {f g : ℕ → K} (hf : IsPRecursive f)
    (hfg : ∀ᶠ n in atTop, f n = g n) : IsPRecursive g :=
  sorry

/-- **Theorem 6.4.9** (linear combinations). If `u, v ∈ K[[x]]` are D-finite and `α, β ∈ K`,
then `αu + βv` is D-finite. -/
theorem IsDFinite.smul_add_smul {u v : K⟦X⟧} (hu : IsDFinite u) (hv : IsDFinite v) (α β : K) :
    IsDFinite (α • u + β • v) :=
  sorry

/-- **Theorem 6.4.9** (products). If `u, v ∈ K[[x]]` are D-finite, then `uv` is D-finite. -/
theorem IsDFinite.mul {u v : K⟦X⟧} (hu : IsDFinite u) (hv : IsDFinite v) : IsDFinite (u * v) :=
  sorry

/-- The series `0` is D-finite (`p₀ = 1`). -/
theorem isDFinite_zero : IsDFinite (0 : K⟦X⟧) :=
  sorry

/-- The function `0` is P-recursive (`P₀ = 1`). -/
theorem isPRecursive_zero : IsPRecursive (0 : ℕ → K) :=
  sorry

end

section

open PowerSeries Polynomial Filter
open scoped RatFunc
variable {K : Type*} [Field K]

/-- **Theorem 6.4.12.** If `f, g : ℕ → K` are P-recursive, then so is their product `fg`. -/
theorem IsPRecursive.mul {f g : ℕ → K} (hf : IsPRecursive f) (hg : IsPRecursive g) :
    IsPRecursive (f * g) :=
  sorry

/-- **Theorem 6.4.12** (equivalent form). If `u, v ∈ K[[x]]` are D-finite, then so is their
Hadamard product `u ∗ v`. -/
theorem IsDFinite.hadamardProd {u v : K⟦X⟧} (hu : IsDFinite u) (hv : IsDFinite v) :
    IsDFinite (EnumerativeCombinatorics.hadamardProd u v) :=
  sorry

end

section

open EnumerativeCombinatorics.NCPowerSeries
namespace NCPowerSeries
open Matrix
variable {X : Type*}
section Field
variable {K : Type*} [Field K]

/-- Lemma 6.5.6, rationality: if `B₁, …, Bₙ` satisfy `∑ⱼ Bⱼ(δᵢⱼ + cᵢⱼ) = dᵢ` for `1 ≤ i ≤ n`,
where every `cᵢⱼ` is rational with zero constant term and every `dᵢ` is rational, then every `Bⱼ`
is rational. -/
theorem isRational_of_linear_system {n : ℕ} (B d : Fin n → NCPowerSeries X K)
    (c : Fin n → Fin n → NCPowerSeries X K) (hc : ∀ i j, IsRational (c i j))
    (hc0 : ∀ i j, constantCoeff (c i j) = 0) (hd : ∀ i, IsRational (d i))
    (hB : ∀ i, ∑ j, B j * ((if i = j then 1 else 0) + c i j) = d i) (j : Fin n) :
    IsRational (B j) :=
  sorry

/-- Lemma 6.5.6, uniqueness: a system `∑ⱼ Bⱼ(δᵢⱼ + cᵢⱼ) = dᵢ` with every `cᵢⱼ` of zero constant
term has at most one solution (no rationality is needed for this). -/
theorem linear_system_unique {n : ℕ} (B B' d : Fin n → NCPowerSeries X K)
    (c : Fin n → Fin n → NCPowerSeries X K) (hc0 : ∀ i j, constantCoeff (c i j) = 0)
    (hB : ∀ i, ∑ j, B j * ((if i = j then 1 else 0) + c i j) = d i)
    (hB' : ∀ i, ∑ j, B' j * ((if i = j then 1 else 0) + c i j) = d i) : B' = B :=
  sorry

end Field
end NCPowerSeries
end

section

open EnumerativeCombinatorics.NCPowerSeries
namespace NCPowerSeries
open Matrix
variable {X : Type*}

/-- Theorem 6.5.7 (fundamental theorem of rational formal series): over a finite alphabet `X`, a
series `S ∈ K⟨⟨X⟩⟩` is rational if and only if it is recognizable. (The book's alphabet is an
arbitrary set; for an infinite alphabet the statement is false, see
`not_isRational_sum_letters`.) -/
theorem isRational_iff_isRecognizable {K : Type*} [Field K] [Finite X] (S : NCPowerSeries X K) :
    IsRational S ↔ IsRecognizable S :=
  sorry

/-- Over an infinite alphabet `X` the series `∑_{x ∈ X} x` (coefficient `1` on the words of
length one, `0` elsewhere) is recognizable but not rational: the finiteness of `X` in Theorem 6.5.7
cannot be dropped. -/
theorem not_isRational_sum_letters {K : Type*} [Field K] [Infinite X] :
    IsRecognizable (fun w => if w.length = 1 then 1 else 0 : NCPowerSeries X K) ∧
      ¬ IsRational (fun w => if w.length = 1 then 1 else 0 : NCPowerSeries X K) :=
  sorry

end NCPowerSeries
end

section

open EnumerativeCombinatorics.NCPowerSeries
namespace NCPowerSeries
open Finset
variable {X : Type*}
section Field
variable {K : Type*} [Field K]

/-- Over a field, a series `S` is invertible in `K⟨⟨X⟩⟩` if and only if its constant term
`⟨S, 1⟩` is nonzero (p. 196). -/
theorem isUnit_iff_constantCoeff_ne_zero (S : NCPowerSeries X K) :
    IsUnit S ↔ constantCoeff S ≠ 0 :=
  sorry

end Field
end NCPowerSeries
end

section

open EnumerativeCombinatorics.NCPowerSeries
namespace NCPowerSeries
open Finset
variable {X : Type*}
section CommRing
variable {K : Type*} [CommRing K]

/-- The inverse of a rational series is rational: if `S ∈ K_rat⟨⟨X⟩⟩` and `S⁻¹` exists then
`S⁻¹ ∈ K_rat⟨⟨X⟩⟩` (Definition 6.5.2(b)). Here `S⁻¹` is `Ring.inverse S`, which is `0` when `S` is
not invertible. -/
theorem IsRational.inverse {S : NCPowerSeries X K} (hS : IsRational S) :
    IsRational (Ring.inverse S) :=
  sorry

end CommRing
end NCPowerSeries
end

section

open EnumerativeCombinatorics.NCPowerSeries
namespace NCPowerSeries
open Matrix
variable {X : Type*}
section Field
variable {K : Type*} [Field K]

/-- Every rational series is recognizable, over any alphabet `X` (the "converse" half of the
proof of Theorem 6.5.7, from facts (i)-(iv)). -/
theorem IsRational.isRecognizable {S : NCPowerSeries X K} (hS : IsRational S) :
    IsRecognizable S :=
  sorry

end Field
end NCPowerSeries
end

section

open EnumerativeCombinatorics.NCPowerSeries
variable {α : Type*}
open EnumerativeCombinatorics.NCPowerSeries

/-- **Example 6.6.8.** Over a finite alphabet `{x_a, y_a}`, the series `∑_{w ∈ Δ} w` of the words
reducing to the identity of the free group is algebraic, over every commutative ring `K`
(p. 206). -/
theorem isAlgebraicNC_ofLanguage_freeGroupIdentityLanguage (K : Type*) [CommRing K]
    (α : Type*) [Finite α] : IsAlgebraicNC (ofLanguage K (freeGroupIdentityLanguage α)) :=
  sorry

/-- **Example 6.6.8**, language form. Over a finite alphabet `{x_a, y_a}`, the language `Δ` is
algebraic over every nontrivial commutative ring `K`: it is the support of an algebraic series
(p. 206). -/
theorem isAlgebraicLanguage_freeGroupIdentityLanguage (K : Type*) [CommRing K] [Nontrivial K]
    (α : Type*) [Finite α] : IsAlgebraicLanguage K (freeGroupIdentityLanguage α) :=
  sorry

end

section

open EnumerativeCombinatorics.NCPowerSeries
open scoped RatFunc
noncomputable section
variable {K : Type*} [Field K]

/-- The second proof of Theorem 6.3.3 (p. 211). Let `F ∈ K[[s, t]]` be rational. Then there is a
rational series `F̃` in two noncommuting letters `s̃ = x_0` and `t̃ = y_0` with coefficients in
`K(x)` (the book's `F̃(s̃, t̃) = P(s̃, x t̃) Q(s̃, x t̃)⁻¹` for `F = P/Q`, `Q(0, 0) ≠ 0`) such that
`F̃(s̃, s̃⁻¹)` is well defined (every coefficient `[s̃ⁱ]F̃(s̃, s̃⁻¹)` exists in `K((x))`) and its
coefficient of `s̃⁰` is `diag F`: the coefficients of the words with as many letters `s̃` as `t̃`
form a summable family in `K((x))` whose sum is `diag F`. -/
theorem exists_isRational_hsum_wordsOver_one_eq_diag (F : MvPowerSeries (Fin 2) K)
    (hF : IsRationalMvSeries F) :
    ∃ S : NCPowerSeries (Fin 1 ⊕ Fin 1) (RatFunc K), S.IsRational ∧ IsLaurentSpecializable S ∧
      ∃ G : HahnSeries.SummableFamily ℤ K (wordsOver (1 : FreeGroup (Fin 1))),
        (∀ w, G w = algebraMap (RatFunc K) (LaurentSeries K) (coeff w.1 S)) ∧
        G.hsum = HahnSeries.ofPowerSeries ℤ K (diag F) :=
  sorry

end
end

section

open EnumerativeCombinatorics.NCPowerSeries
open scoped RatFunc
noncomputable section
variable {α K : Type*} [Field K]

/-- Every polynomial `S ∈ K(t)⟨X, Y⟩` has a well-defined specialization `S(X, X⁻¹)`: each fibre
`{w : w(X, X⁻¹) = u}` carries only finitely many nonzero coefficients, so the family is summable
(p. 209). In particular `IsLaurentSpecializable` is satisfiable. -/
theorem isLaurentSpecializable_of_mem_polynomials {S : NCPowerSeries (α ⊕ α) (RatFunc K)}
    (hS : S ∈ (polynomials : Subalgebra (RatFunc K) (NCPowerSeries (α ⊕ α) (RatFunc K)))) :
    IsLaurentSpecializable S :=
  sorry

/-- **Theorem 6.7.1** (p. 210). Let `S ∈ K(t)_rat⟨⟨X, Y⟩⟩` ((6.52)) and let `u` be a noncommutative
Laurent monomial in `X`. If the coefficient `[u]S(X, X⁻¹) ∈ K((t))` is well defined, that is, the
coefficients `⟨S, w⟩` of the words `w` with `w(X, X⁻¹) = u` form a summable family `F` in `K((t))`,
then its sum `[u]S(X, X⁻¹)` is algebraic over `K(t)`. (The book assumes well-definedness at every
`u`, `IsLaurentSpecializable S`; only the given `u` is needed.) -/
theorem isAlgebraic_hsum_wordsOver [Finite α] {S : NCPowerSeries (α ⊕ α) (RatFunc K)}
    (hS : S.IsRational) (u : FreeGroup α) (F : HahnSeries.SummableFamily ℤ K (wordsOver u))
    (hF : ∀ w, F w = algebraMap (RatFunc K) (LaurentSeries K) (coeff w.1 S)) :
    IsAlgebraic (RatFunc K) F.hsum :=
  sorry

end
end

section

open EnumerativeCombinatorics.NCPowerSeries
noncomputable section

/-- If `S ∈ K_rat⟨⟨X⟩⟩` and `T ∈ K_alg⟨⟨X⟩⟩`, then the Hadamard product
`S ⊙ T = ∑_w ⟨S, w⟩⟨T, w⟩ w` is algebraic, `S ⊙ T ∈ K_alg⟨⟨X⟩⟩` (Proposition 6.6.12, p. 208;
the alphabet `X` is finite, as throughout Section 6.6). -/
theorem isAlgebraicNC_hadamard {X K : Type*} [Field K] [Finite X] {S T : NCPowerSeries X K}
    (hS : S.IsRational) (hT : IsAlgebraicNC T) : IsAlgebraicNC (S.hadamard T) :=
  sorry

end
end

section

open EnumerativeCombinatorics.NCPowerSeries MvPolynomial
universe u v
section FractionField
variable {X K : Type*} [Field K]

/-- A power series `η ∈ K[[X]]` is algebraic over `K[X]` if and only if it is algebraic over the
field `K(X)` of rational functions, in any field `L` containing `K[[X]]` and `K(X)` compatibly
with `K[X] ⊆ K[[X]]` and `K[X] ⊆ K(X)`: the reading of "algebraic over the field `K(X)`" in
Theorem 6.6.10 (p. 207). -/
theorem isAlgebraic_iff_isAlgebraic_fractionRing {L : Type*} [Field L]
    [Algebra (MvPowerSeries X K) L] [Algebra (FractionRing (MvPolynomial X K)) L]
    (hinj : Function.Injective (algebraMap (MvPowerSeries X K) L))
    (hcomp : ∀ a : MvPolynomial X K,
      algebraMap (FractionRing (MvPolynomial X K)) L
          (algebraMap (MvPolynomial X K) (FractionRing (MvPolynomial X K)) a) =
        algebraMap (MvPowerSeries X K) L (algebraMap (MvPolynomial X K) (MvPowerSeries X K) a))
    (η : MvPowerSeries X K) :
    IsAlgebraic (MvPolynomial X K) η ↔
      IsAlgebraic (FractionRing (MvPolynomial X K)) (algebraMap (MvPowerSeries X K) L η) :=
  sorry

/-- A field `L` as in `isAlgebraic_iff_isAlgebraic_fractionRing` exists: the fraction field of
the domain `K[[X]]`, containing `K(X)` (p. 207). -/
theorem exists_field_algebra_mvPowerSeries_fractionRing (X : Type u) (K : Type v) [Field K] :
    ∃ (L : Type (max u v)) (_ : Field L) (_ : Algebra (MvPowerSeries X K) L)
      (_ : Algebra (FractionRing (MvPolynomial X K)) L),
      Function.Injective (algebraMap (MvPowerSeries X K) L) ∧
        ∀ a : MvPolynomial X K,
          algebraMap (FractionRing (MvPolynomial X K)) L
              (algebraMap (MvPolynomial X K) (FractionRing (MvPolynomial X K)) a) =
            algebraMap (MvPowerSeries X K) L
              (algebraMap (MvPolynomial X K) (MvPowerSeries X K) a) :=
  sorry

/-- **Theorem 6.6.10.** Let `S ∈ K_alg⟨⟨X⟩⟩`, where `X` is a finite alphabet. Then `φ(S)` is
algebraic over the field `K(X)` of rational functions in the commuting variables `X`: it is
algebraic over `K[X]` in `K[[X]]`, equivalently over `K(X)` in any field containing both
(`isAlgebraic_iff_isAlgebraic_fractionRing`) (p. 207). -/
theorem isAlgebraic_abelianize [Finite X] {S : NCPowerSeries X K} (hS : IsAlgebraicNC S) :
    IsAlgebraic (MvPolynomial X K) (abelianize S) :=
  sorry

end FractionField
end

section

open MvPolynomial

/-- **Lemma 6.6.9.** Suppose that `α₁, …, αₙ` belong to an extension field `L` of a field `K`
and that there are polynomials `f₁, …, fₙ ∈ K[x₁, …, xₙ]` with (i) `fᵢ(α₁, …, αₙ) = 0` for
`1 ≤ i ≤ n` and (ii) `det(∂fᵢ/∂αⱼ) ≠ 0`. Then each `αᵢ` is algebraic over `K` (p. 206). -/
theorem isAlgebraic_of_aeval_eq_zero_of_det_ne_zero {F L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) F) (α : Fin n → L)
    (hf : ∀ i, aeval α (f i) = 0)
    (hJ : (Matrix.of fun i j => aeval α (pderiv j (f i))).det ≠ 0) (i : Fin n) :
    IsAlgebraic F (α i) :=
  sorry

/-- **Lemma 6.6.9**, "in fact, separably algebraic". Under the hypotheses (i) and (ii) of
Lemma 6.6.9, each `αᵢ` is separable over `K` (p. 206). -/
theorem isSeparable_of_aeval_eq_zero_of_det_ne_zero {F L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} (f : Fin n → MvPolynomial (Fin n) F) (α : Fin n → L)
    (hf : ∀ i, aeval α (f i) = 0)
    (hJ : (Matrix.of fun i j => aeval α (pderiv j (f i))).det ≠ 0) (i : Fin n) :
    IsSeparable F (α i) :=
  sorry

end

section

open EnumerativeCombinatorics.NCPowerSeries
open scoped RatFunc
noncomputable section
section Resolvent
variable {α K : Type*} [Field K]

/-- **Corollary 6.7.2** (p. 210). Let `P` be a noncommutative Laurent polynomial over `K` in the
variables `X = (x_1, …, x_k)`, i.e. `P ∈ K[F_k]`, the group algebra of the free group, and let
`u ∈ F_k` be a noncommutative Laurent monomial. Then the power series
`y = ∑_{n ≥ 0} ([u]Pⁿ) tⁿ ∈ K[[t]]` is algebraic (Definition 6.1.1). The `k` generators are any
finite type `α`. -/
theorem isAlgebraicSeries_mk_coeff_pow [Finite α] (P : MonoidAlgebra K (FreeGroup α))
    (u : FreeGroup α) : IsAlgebraicSeries (PowerSeries.mk fun n => (P ^ n).coeff u) :=
  sorry

end Resolvent
end
end

section

open EnumerativeCombinatorics.NCPowerSeries
variable {X K ι : Type*} [CommRing K]

/-- **Proposition 6.6.3.** Every proper algebraic system `(p₁, …, pₙ)` has a unique solution
`R = (R₁, …, Rₙ) ∈ K⟨⟨X⟩⟩ⁿ` (p. 203). Stated for unknowns indexed by any type `ι` and
coefficients in any commutative ring. -/
theorem existsUnique_isAlgSystemSolution (p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι)))
    (hp : IsProperAlgebraicSystem p) : ∃! R, IsAlgSystemSolution p R :=
  sorry

/-- Every constant series `c ∈ K ⊆ K⟨⟨X⟩⟩` is algebraic: `c - ⟨c, 1⟩ = 0` is the component of
the solution `R₁ = 0` of the proper algebraic system `z₁ = 0` (Definition 6.6.4(a), p. 204). -/
theorem isAlgebraicNC_algebraMap (c : K) :
    IsAlgebraicNC (algebraMap K (NCPowerSeries X K) c) :=
  sorry

end

section

/-- **Definition 7.8.1**: a specialization of `Λ = Λ_ℚ` in a commutative `ℚ`-algebra `A` is a
`ℚ`-algebra homomorphism `Λ → A`. -/
theorem specialization_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    Specialization A = (symmetricFunctions ℚ →ₐ[ℚ] A) :=
  sorry

/-- **Definition 7.10.1**: the Schur function `s_λ = ∑_T x^T` and the skew Schur function
`s_{λ/μ} = ∑_T x^T`, over the SSYT `T` of shape `λ` (resp. `λ/μ`): the coefficient of `x^α` is
the Kostka number `K_{λα}` (resp. `K_{λ/μ,α}`), the number of such `T` of type `α`. -/
theorem coeff_schurFun_and_coeff_skewSchurFun (R : Type*) [CommRing R] :
    (∀ (lam : YoungDiagram) (α : ℕ →₀ ℕ),
      MvPowerSeries.coeff α (schurFun R lam) = (kostka lam α : R)) ∧
    ∀ (lam μ : YoungDiagram) (α : ℕ →₀ ℕ),
      MvPowerSeries.coeff α (skewSchurFun R lam μ) = (skewKostka lam μ α : R) :=
  sorry

/-- **Definition 7.24.1**: for a finite set `K` of permutations of `S`, the augmented cycle
indicator is `Z̃_K = ∑_{w ∈ K} p_{ρ(w)}` and the cycle indicator is `Z_K = (1/#K) Z̃_K`. -/
theorem augCycleIndicator_eq_and_cycleIndicatorOf_eq {S : Type*} [Fintype S] [DecidableEq S]
    (R : Type*) [CommRing R] (K : Finset (Equiv.Perm S)) :
    augCycleIndicator R K = ∑ w ∈ K, psumPartFun R w.partition ∧
      cycleIndicatorOf K = (K.card : ℚ)⁻¹ • augCycleIndicator ℚ K :=
  sorry

end

section

open MvPowerSeries
variable (R : Type*) [CommRing R]

/-- `h_n ∈ Λⁿ_R` (p. 294). -/
theorem hsymmFun_mem_symmetricFunctionsDeg (n : ℕ) :
    hsymmFun R n ∈ symmetricFunctionsDeg R n :=
  sorry

/-- `h_λ ∈ Λⁿ_R` for `λ ⊢ n` (p. 294). -/
theorem hsymmPartFun_mem_symmetricFunctionsDeg {n : ℕ} (l : n.Partition) :
    hsymmPartFun R l ∈ symmetricFunctionsDeg R n :=
  sorry

/-- Proposition 7.5.1, p. 294: for `λ ⊢ n` and a weak composition `α` of `n`, the coefficient of
`x^α` in `h_λ` is the number of `ℕ`-matrices `A` with `row(A) = λ` and `col(A) = α`. -/
theorem coeff_hsymmPartFun {n : ℕ} (l : n.Partition) (α : ℕ →₀ ℕ) (hα : α.degree = n) :
    coeff α (hsymmPartFun R l) = (natMatrixCount (partitionExp l) α : R) :=
  sorry

/-- (7.7), Proposition 7.5.1, p. 294: `h_λ = ∑_{μ ⊢ n} N_{λμ} m_μ`. -/
theorem hsymmPartFun_eq_sum_natMatrixCount_smul_monomialSymm {n : ℕ} (l : n.Partition) :
    hsymmPartFun R l =
      ∑ μ : n.Partition, (natMatrixCount (partitionExp l) (partitionExp μ) : R) •
        monomialSymm R μ :=
  sorry

/-- Corollary 7.5.2, p. 294: `N_{λμ} = N_{μλ}` for `λ, μ ⊢ n`. -/
theorem natMatrixCount_partitionExp_comm {n : ℕ} (l μ : n.Partition) :
    natMatrixCount (partitionExp l) (partitionExp μ) =
      natMatrixCount (partitionExp μ) (partitionExp l) :=
  sorry

/-- p. 295: `e_k(1ⁿ) = ∑_{1 ≤ i_1 < ⋯ < i_k ≤ n} 1 = (n choose k)`. -/
theorem evalOnes_esymmFun (n k : ℕ) :
    evalOnes R n (esymmFun R k) = (n.choose k : R) :=
  sorry

/-- p. 295: `h_k(1ⁿ) = ∑_{1 ≤ i_1 ≤ ⋯ ≤ i_k ≤ n} 1 = ((n multichoose k))`. -/
theorem evalOnes_hsymmFun (n k : ℕ) :
    evalOnes R n (hsymmFun R k) = (Nat.multichoose n k : R) :=
  sorry

end

section

/-- Conjugation is an anti-automorphism of dominance order (p. 288): `μ ≤ λ` if and only if
`λ' ≤ μ'`. -/
theorem dominanceLE_iff_partitionConjugate {n : ℕ} (μ l : n.Partition) :
    DominanceLE μ l ↔ DominanceLE (partitionConjugate l) (partitionConjugate μ) :=
  sorry

/-- Reverse lexicographic order is a linear order on `Par(n)` (p. 289). -/
theorem isLinearOrder_revLexLE (n : ℕ) : IsLinearOrder n.Partition RevLexLE :=
  sorry

/-- Reverse lexicographic order is a linear extension of dominance order (p. 289): `μ ≤ λ`
implies `μ ≤^R λ`. -/
theorem revLexLE_of_dominanceLE {n : ℕ} {μ l : n.Partition} (h : DominanceLE μ l) :
    RevLexLE μ l :=
  sorry

end

section

open MvPowerSeries
variable (R : Type*) [CommRing R]

/-- (7.2), first equality, p. 290: `e_n = m_{1ⁿ}`. -/
theorem esymmFun_eq_monomialSymm_onesPartition (n : ℕ) :
    esymmFun R n = monomialSymm R (onesPartition n) :=
  sorry

/-- `e_n ∈ Λⁿ_R` (p. 290). -/
theorem esymmFun_mem_symmetricFunctionsDeg (n : ℕ) :
    esymmFun R n ∈ symmetricFunctionsDeg R n :=
  sorry

/-- `e_λ ∈ Λⁿ_R` for `λ ⊢ n` (p. 290). -/
theorem esymmPartFun_mem_symmetricFunctionsDeg {n : ℕ} (l : n.Partition) :
    esymmPartFun R l ∈ symmetricFunctionsDeg R n :=
  sorry

/-- Proposition 7.4.1, p. 290: for `λ ⊢ n` and a weak composition `α` of `n`, the coefficient of
`x^α` in `e_λ` is the number of `(0,1)`-matrices `A` with `row(A) = λ` and `col(A) = α`. -/
theorem coeff_esymmPartFun {n : ℕ} (l : n.Partition) (α : ℕ →₀ ℕ) (hα : α.degree = n) :
    coeff α (esymmPartFun R l) = (zeroOneMatrixCount (partitionExp l) α : R) :=
  sorry

/-- (7.3), Proposition 7.4.1, p. 290: `e_λ = ∑_{μ ⊢ n} M_{λμ} m_μ`. -/
theorem esymmPartFun_eq_sum_smul_monomialSymm {n : ℕ} (l : n.Partition) :
    esymmPartFun R l = ∑ μ : n.Partition,
      (zeroOneMatrixCount (partitionExp l) (partitionExp μ) : R) • monomialSymm R μ :=
  sorry

/-- Corollary 7.4.2, p. 291: `M_{λμ} = M_{μλ}` for `λ, μ ⊢ n`. -/
theorem zeroOneMatrixCount_partitionExp_comm {n : ℕ} (l μ : n.Partition) :
    zeroOneMatrixCount (partitionExp l) (partitionExp μ) =
      zeroOneMatrixCount (partitionExp μ) (partitionExp l) :=
  sorry

end

section

/-- **Theorem 7.4.4**, first clause (p. 292): for `λ, μ ⊢ n`, `M_{λμ} = 0` unless `μ ≤ λ'` in
dominance order. -/
theorem dominanceLE_partitionConjugate_of_zeroOneMatrixCount_ne_zero {n : ℕ}
    (l μ : n.Partition) (h : zeroOneMatrixCount (partitionExp l) (partitionExp μ) ≠ 0) :
    DominanceLE μ (partitionConjugate l) :=
  sorry

/-- **Theorem 7.4.4**, second clause (p. 292): for `λ ⊢ n`, `M_{λλ'} = 1`. -/
theorem zeroOneMatrixCount_partitionConjugate {n : ℕ} (l : n.Partition) :
    zeroOneMatrixCount (partitionExp l) (partitionExp (partitionConjugate l)) = 1 :=
  sorry

end

section

variable (R : Type*) [CommRing R]

/-- **Theorem 7.4.4**, "Hence" (p. 292): `{e_λ : λ ⊢ n}` is a basis of `Λⁿ_R`. -/
theorem exists_basis_symmetricFunctionsDeg_esymmPartFun (n : ℕ) :
    ∃ b : Module.Basis (Nat.Partition n) R (symmetricFunctionsDeg R n),
      ∀ μ, (b μ : MvPowerSeries ℕ R) = esymmPartFun R μ :=
  sorry

/-- **Theorem 7.4.4**, parenthesis (p. 292): `{e_λ : λ ∈ Par}` is a basis of `Λ_R`. -/
theorem exists_basis_symmetricFunctions_esymmPartFun :
    ∃ b : Module.Basis Par R (symmetricFunctions R),
      ∀ l : Par, (b l : MvPowerSeries ℕ R) = esymmPartFun R l.2 :=
  sorry

/-- **Theorem 7.4.4**, "Equivalently" (pp. 292-293), the fundamental theorem of symmetric
functions: `e_1, e_2, …` are algebraically independent and generate `Λ_R`, i.e.
`Λ_R = R[e_1, e_2, …]`: there is an `R`-algebra isomorphism from the polynomial ring in variables
indexed by `ℕ+` onto `Λ_R` sending `X n` to `e_n`. -/
theorem exists_algEquiv_mvPolynomial_symmetricFunctions :
    ∃ φ : MvPolynomial ℕ+ R ≃ₐ[R] symmetricFunctions R,
      ∀ n : ℕ+, (φ (MvPolynomial.X n) : MvPowerSeries ℕ R) = esymmFun R n :=
  sorry

end

section

variable (R : Type*) [CommRing R]

/-- `Λ_R` is a graded algebra (p. 287): `1 ∈ Λ⁰_R`, and if `f ∈ Λᵐ_R` and `g ∈ Λⁿ_R` then
`fg ∈ Λᵐ⁺ⁿ_R`. -/
theorem symmetricFunctionsDeg_gradedMonoid :
    SetLike.GradedMonoid (symmetricFunctionsDeg R) :=
  sorry

/-- (7.1), p. 286: `Λ_R = Λ⁰_R ⊕ Λ¹_R ⊕ ⋯` as an internal direct sum: the `Λⁿ_R` are independent
and together span `Λ_R`. -/
theorem iSupIndep_symmetricFunctionsDeg_and_iSup_eq :
    iSupIndep (symmetricFunctionsDeg R) ∧
      ⨆ n, symmetricFunctionsDeg R n = Subalgebra.toSubmodule (symmetricFunctions R) :=
  sorry

end

section

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section DualCauchy
variable (R : Type*) [CommRing R] [TopologicalSpace R]

/-- **Proposition 7.4.3, (7.4).** The product `∏_{i,j ≥ 1} (1 + x_i y_j)` converges to the dual
Cauchy kernel, and so does `∑_{λ, μ ∈ Par} M_{λμ} m_λ(x) m_μ(y)`. The factor of the pair
`(i, j)` is `1 + x_{i+1} y_{j+1}` (Lean indices are shifted by one). -/
theorem hasProd_one_add_and_hasSum_zeroOneMatrixCount_dualCauchyKernel :
    HasProd (fun p : ℕ × ℕ =>
        (1 + X (Sum.inl p.1) * X (Sum.inr p.2) : MvPowerSeries (ℕ ⊕ ℕ) R))
      (dualCauchyKernel R) ∧
    HasSum (fun q : Par × Par =>
        (zeroOneMatrixCount (partitionExp q.1.2) (partitionExp q.2.2) : R) •
          (xVars R (monomialSymm R q.1.2) * yVars R (monomialSymm R q.2.2)))
      (dualCauchyKernel R) :=
  sorry

/-- **Proposition 7.4.3, (7.5).** `∑_{λ ∈ Par} m_λ(x) e_λ(y)` converges to the dual Cauchy
kernel `∏_{i,j} (1 + x_i y_j)`. -/
theorem hasSum_monomialSymm_mul_esymmPartFun_dualCauchyKernel :
    HasSum (fun l : Par => xVars R (monomialSymm R l.2) * yVars R (esymmPartFun R l.2))
      (dualCauchyKernel R) :=
  sorry

end DualCauchy
end

section

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section Cauchy
variable (K : Type*) [Field K] [TopologicalSpace K]

/-- **Proposition 7.5.3, (7.9).** The product `∏_{i,j ≥ 1} (1 - x_i y_j)⁻¹` converges to the
Cauchy kernel, and so does `∑_{λ, μ ∈ Par} N_{λμ} m_λ(x) m_μ(y)`. The factor of the pair
`(i, j)` is `(1 - x_{i+1} y_{j+1})⁻¹`, the inverse in the ring of power series (Lean indices are
shifted by one). -/
theorem hasProd_inv_one_sub_and_hasSum_natMatrixCount_cauchyKernel :
    HasProd (fun p : ℕ × ℕ =>
        ((1 - X (Sum.inl p.1) * X (Sum.inr p.2))⁻¹ : MvPowerSeries (ℕ ⊕ ℕ) K))
      (cauchyKernel K) ∧
    HasSum (fun q : Par × Par =>
        (natMatrixCount (partitionExp q.1.2) (partitionExp q.2.2) : K) •
          (xVars K (monomialSymm K q.1.2) * yVars K (monomialSymm K q.2.2)))
      (cauchyKernel K) :=
  sorry

/-- **Proposition 7.5.3, (7.10).** `∑_{λ ∈ Par} m_λ(x) h_λ(y)` converges to the Cauchy kernel
`∏_{i,j} (1 - x_i y_j)⁻¹`. -/
theorem hasSum_monomialSymm_mul_hsymmPartFun_cauchyKernel :
    HasSum (fun l : Par => xVars K (monomialSymm K l.2) * yVars K (hsymmPartFun K l.2))
      (cauchyKernel K) :=
  sorry

end Cauchy
end

section

open MvPowerSeries
variable (R : Type*) [CommRing R]

/-- `m_λ ∈ Λⁿ_R` for `λ ⊢ n` (p. 289). -/
theorem monomialSymm_mem_symmetricFunctionsDeg {n : ℕ} (μ : n.Partition) :
    monomialSymm R μ ∈ symmetricFunctionsDeg R n :=
  sorry

/-- If `f ∈ Λⁿ_R` then `f = ∑_{λ ⊢ n} c_λ m_λ`, where `c_λ` is the coefficient of `x^λ` in `f`
(p. 289). -/
theorem eq_sum_coeff_partitionExp_smul_monomialSymm {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R n) :
    f = ∑ μ : n.Partition, coeff (partitionExp μ) f • monomialSymm R μ :=
  sorry

/-- The monomial symmetric functions `m_λ`, `λ ⊢ n`, form a basis of `Λⁿ_R` (pp. 289-290). -/
theorem exists_basis_symmetricFunctionsDeg_monomialSymm (n : ℕ) :
    ∃ b : Module.Basis (Nat.Partition n) R (symmetricFunctionsDeg R n),
      ∀ μ, (b μ : MvPowerSeries ℕ R) = monomialSymm R μ :=
  sorry

/-- Over a field `K`, `dim Λⁿ_K = p(n)`, the number of partitions of `n` (p. 290). -/
theorem finrank_symmetricFunctionsDeg (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (symmetricFunctionsDeg K n) = numPartitions n :=
  sorry

/-- The monomial symmetric functions `m_λ`, `λ ∈ Par`, form a basis of `Λ_R` (p. 290). -/
theorem exists_basis_symmetricFunctions_monomialSymm :
    ∃ b : Module.Basis Par R (symmetricFunctions R),
      ∀ l : Par, (b l : MvPowerSeries ℕ R) = monomialSymm R l.2 :=
  sorry

end

section

/-- The Young diagram of the conjugate partition `λ'` is the transpose of the Young diagram
of `λ` (p. 287). -/
theorem youngDiagramOf_partitionConjugate {n : ℕ} (l : n.Partition) :
    youngDiagramOf (partitionConjugate l) = (youngDiagramOf l).transpose :=
  sorry

/-- Containment of partitions is containment of their Young diagrams (pp. 287-288): for
`μ ⊢ m` and `λ ⊢ n`, `μ_i ≤ λ_i` for every `i` if and only if the diagram of `μ` lies in the
diagram of `λ`. -/
theorem forall_partitionPart_le_iff_youngDiagramOf_le {m n : ℕ} (μ : m.Partition)
    (l : n.Partition) :
    (∀ i, partitionPart μ i ≤ partitionPart l i) ↔ youngDiagramOf μ ≤ youngDiagramOf l :=
  sorry

end

section

open scoped MvPowerSeries.WithPiTopology

/-- Proposition 7.7.4, first equality of (7.20) (p. 299):
`∏_{i,j} (1 - x_i y_j)⁻¹ = exp ∑_{n ≥ 1} (1/n) p_n(x) p_n(y)`. The series
`∑_{n ≥ 1} (1/n) p_n(x) p_n(y)` (indexed by `n + 1`) has a sum `S`, and the Cauchy kernel is
`exp` of `S`. -/
theorem cauchyKernel_eq_exp :
    ∃ S : MvPowerSeries (ℕ ⊕ ℕ) ℚ,
      HasSum (fun n : ℕ => ((n + 1 : ℚ)⁻¹) •
        (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) S ∧
      cauchyKernel ℚ = (PowerSeries.exp ℚ).subst S :=
  sorry

/-- Proposition 7.7.4, (7.20) (p. 299):
`∏_{i,j} (1 - x_i y_j)⁻¹ = ∑_{λ ∈ Par} z_λ⁻¹ p_λ(x) p_λ(y)`. -/
theorem hasSum_psumPartFun_cauchyKernel :
    HasSum (fun lam : Par => ((zee lam.2 : ℚ)⁻¹) •
      (xVars ℚ (psumPartFun ℚ lam.2) * yVars ℚ (psumPartFun ℚ lam.2))) (cauchyKernel ℚ) :=
  sorry

/-- Proposition 7.7.4, first equality of (7.21) (p. 299):
`∏_{i,j} (1 + x_i y_j) = exp ∑_{n ≥ 1} (1/n) (-1)^{n-1} p_n(x) p_n(y)`. The series (indexed by
`n + 1`, so the sign is `(-1)^n`) has a sum `S`, and the dual Cauchy kernel is `exp` of `S`. -/
theorem dualCauchyKernel_eq_exp :
    ∃ S : MvPowerSeries (ℕ ⊕ ℕ) ℚ,
      HasSum (fun n : ℕ => ((-1 : ℚ) ^ n * (n + 1 : ℚ)⁻¹) •
        (xVars ℚ (psumFun ℚ (n + 1)) * yVars ℚ (psumFun ℚ (n + 1)))) S ∧
      dualCauchyKernel ℚ = (PowerSeries.exp ℚ).subst S :=
  sorry

/-- Proposition 7.7.4, (7.21) (p. 299):
`∏_{i,j} (1 + x_i y_j) = ∑_{λ ∈ Par} z_λ⁻¹ ε_λ p_λ(x) p_λ(y)`. -/
theorem hasSum_psumPartFun_dualCauchyKernel :
    HasSum (fun lam : Par => ((zee lam.2 : ℚ)⁻¹ * (partitionSign lam.2 : ℚ)) •
        (xVars ℚ (psumPartFun ℚ lam.2) * yVars ℚ (psumPartFun ℚ lam.2)))
      (dualCauchyKernel ℚ) :=
  sorry

end

section

open Finset

/-- (7.18), p. 299: for `ρ ⊢ n`, the number of `w ∈ 𝔖_n` of cycle type `ρ` is `n!/z_ρ`. -/
theorem card_partition_eq_div_zee {n : ℕ} (ρ : n.Partition) :
    ((univ.filter fun w : Equiv.Perm (Fin n) => w.partition.parts = ρ.parts).card : ℚ) =
      n.factorial / zee ρ :=
  sorry

/-- p. 299: every `λ ⊢ n` is the cycle type of some `w ∈ 𝔖_n`. -/
theorem exists_partition_parts_eq {n : ℕ} (lam : n.Partition) :
    ∃ w : Equiv.Perm (Fin n), w.partition.parts = lam.parts :=
  sorry

/-- **Proposition 7.7.3**, p. 299: if `λ ⊢ n` and `w ∈ 𝔖_n` has cycle type `λ`, then `z_λ` is
the number of `v ∈ 𝔖_n` with `vw = wv`. -/
theorem card_commute_eq_zee {n : ℕ} (lam : n.Partition) (w : Equiv.Perm (Fin n))
    (hw : w.partition.parts = lam.parts) :
    Nat.card {v : Equiv.Perm (Fin n) // Commute v w} = zee lam :=
  sorry

/-- p. 299: for `w ∈ 𝔖_n`, `ε_{ρ(w)}` is the sign of `w`. -/
theorem sign_eq_partitionSign {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign w : ℤˣ) : ℤ) = partitionSign w.partition :=
  sorry

end

section

open MvPowerSeries Finset
variable {R : Type*} [CommRing R]

/-- (7.13), p. 296: for `n ≥ 1`, `∑_{i=0}^n (-1)^i e_i h_{n-i} = 0`. -/
theorem sum_neg_one_pow_mul_esymmFun_mul_hsymmFun {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (-1) ^ i * esymmFun R i * hsymmFun R (n - i) = 0 :=
  sorry

end

section

variable (R : Type*) [CommRing R]
open Finset

/-- Theorem 7.6.1, p. 296: `ω` is an involution of `Λ_R`, `ω(ω f) = f` for every `f ∈ Λ_R`. -/
theorem omegaInvolution_omegaInvolution {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctions R) :
    omegaInvolution R (omegaInvolution R f) = f :=
  sorry

/-- Theorem 7.6.1, p. 296: `ω(h_n) = e_n` for every `n` (for `n = 0`, `ω 1 = 1`). -/
theorem omegaInvolution_hsymmFun (n : ℕ) :
    omegaInvolution R (hsymmFun R n) = esymmFun R n :=
  sorry

/-- Theorem 7.6.1, p. 296: `ω(h_λ) = e_λ` for every partition `λ`. -/
theorem omegaInvolution_hsymmPartFun {n : ℕ} (μ : n.Partition) :
    omegaInvolution R (hsymmPartFun R μ) = esymmPartFun R μ :=
  sorry

/-- Corollary 7.6.2, p. 297: `{h_λ : λ ⊢ n}` is a basis of `Λⁿ_R`. -/
theorem exists_basis_hsymmPartFun (n : ℕ) :
    ∃ b : Module.Basis n.Partition R (symmetricFunctionsDeg R n),
      ∀ μ, (b μ : MvPowerSeries ℕ R) = hsymmPartFun R μ :=
  sorry

/-- Corollary 7.6.2, p. 297: `{h_λ : λ ∈ Par}` is a basis of `Λ_R`. -/
theorem exists_basis_hsymmPartFun_par :
    ∃ b : Module.Basis Par R (symmetricFunctions R),
      ∀ μ : Par, (b μ : MvPowerSeries ℕ R) = hsymmPartFun R μ.2 :=
  sorry

/-- Corollary 7.6.2, p. 297: `h_1, h_2, …` are algebraically independent and generate `Λ_R`,
`Λ_R = R[h_1, h_2, …]`: an `R`-algebra isomorphism `MvPolynomial ℕ+ R ≃ₐ[R] Λ_R` sending `X n`
to `h_n`. -/
theorem exists_algEquiv_hsymmFun :
    ∃ e : MvPolynomial ℕ+ R ≃ₐ[R] symmetricFunctions R,
      ∀ n : ℕ+, (e (MvPolynomial.X n) : MvPowerSeries ℕ R) = hsymmFun R n :=
  sorry

end

section

open MvPowerSeries Finset
variable (R : Type*) [CommRing R]

/-- `ω` maps `Λ_R` into `Λ_R`, is multiplicative and unital on `Λ_R`, and `ω(e_n) = h_n` for
every `n ≥ 1` (p. 296): it is the book's algebra endomorphism of `Λ`. -/
theorem omega_spec :
    (∀ f ∈ symmetricFunctions R, omegaInvolution R f ∈ symmetricFunctions R) ∧
    (∀ f ∈ symmetricFunctions R, ∀ g ∈ symmetricFunctions R,
      omegaInvolution R (f * g) = omegaInvolution R f * omegaInvolution R g) ∧
    omegaInvolution R 1 = 1 ∧
    ∀ n, 1 ≤ n → omegaInvolution R (esymmFun R n) = hsymmFun R n :=
  sorry

/-- An `R`-algebra endomorphism `φ` of `Λ_R` with `φ(e_n) = h_n` for every `n ≥ 1` agrees with `ω`
on `Λ_R` (p. 296: an algebra endomorphism of `Λ` is determined by its values on the `e_n`). -/
theorem eq_omega_of_algHom (φ : symmetricFunctions R →ₐ[R] symmetricFunctions R)
    (hφ : ∀ n, 1 ≤ n → ∀ he : esymmFun R n ∈ symmetricFunctions R,
      (φ ⟨esymmFun R n, he⟩ : MvPowerSeries ℕ R) = hsymmFun R n)
    (f : symmetricFunctions R) :
    (φ f : MvPowerSeries ℕ R) = omegaInvolution R f :=
  sorry

/-- `ω(e_λ) = h_λ` for every partition `λ` (p. 296). -/
theorem omegaInvolution_esymmPartFun {n : ℕ} (μ : n.Partition) :
    omegaInvolution R (esymmPartFun R μ) = hsymmPartFun R μ :=
  sorry

end

section

variable (R : Type*) [CommRing R]

/-- **Proposition 7.7.5** (p. 300). For a partition `λ ⊢ n`, `ω p_λ = ε_λ p_λ`: the power sum
`p_λ` is an eigenvector of `ω` with eigenvalue `ε_λ`. -/
theorem omegaInvolution_psumPartFun {n : ℕ} (lam : n.Partition) :
    omegaInvolution R (psumPartFun R lam) = (partitionSign lam : R) • psumPartFun R lam :=
  sorry

/-- **Proposition 7.7.6**, (7.22) (p. 301): `h_n = ∑_{λ ⊢ n} z_λ⁻¹ p_λ`. -/
theorem hsymmFun_eq_sum_psumPartFun (n : ℕ) :
    hsymmFun ℚ n = ∑ lam : n.Partition, ((zee lam : ℚ)⁻¹) • psumPartFun ℚ lam :=
  sorry

/-- **Proposition 7.7.6**, (7.23) (p. 301): `e_n = ∑_{λ ⊢ n} ε_λ z_λ⁻¹ p_λ`. -/
theorem esymmFun_eq_sum_psumPartFun (n : ℕ) :
    esymmFun ℚ n =
      ∑ lam : n.Partition, ((partitionSign lam : ℚ) * (zee lam : ℚ)⁻¹) • psumPartFun ℚ lam :=
  sorry

end

section

open MvPowerSeries Finset
variable (R : Type*) [CommRing R]

/-- Proposition 7.7.1 (p. 297): `p_λ = ∑_{μ ⊢ n} R_{λμ} m_μ`, where `R_{λμ}` is the number of
ordered partitions of `[ℓ(λ)]` with block sums the parts of `μ`. -/
theorem psumPartFun_eq_sum_orderedPartitionCount {n : ℕ} (lam : n.Partition) :
    psumPartFun R lam =
      ∑ μ : n.Partition, (orderedPartitionCount lam μ : R) • monomialSymm R μ :=
  sorry

/-- Corollary 7.7.2 (p. 298): if the coefficient `R_{λμ}` of `x^μ` in `p_λ` is nonzero, then
`λ ≤ μ` in dominance order. -/
theorem dominanceLE_of_coeff_psumPartFun_ne_zero {n : ℕ} (lam μ : n.Partition)
    (h : coeff (partitionExp μ) (psumPartFun R lam) ≠ 0) : DominanceLE lam μ :=
  sorry

/-- (7.16), p. 298: the coefficient `R_{λλ}` of `x^λ` in `p_λ` is `∏ᵢ mᵢ(λ)!`. -/
theorem coeff_partitionExp_psumPartFun_self {n : ℕ} (lam : n.Partition) :
    coeff (partitionExp lam) (psumPartFun R lam) =
      ∏ i ∈ lam.parts.toFinset, ((lam.parts.count i).factorial : R) :=
  sorry

/-- Corollary 7.7.2 (p. 298): `{p_λ : λ ⊢ n}` is a basis of `Λⁿ_ℚ`. -/
theorem exists_basis_psumPartFun (n : ℕ) :
    ∃ b : Module.Basis n.Partition ℚ (symmetricFunctionsDeg ℚ n),
      ∀ lam, (b lam : MvPowerSeries ℕ ℚ) = psumPartFun ℚ lam :=
  sorry

/-- Corollary 7.7.2 (p. 298): `{p_λ : λ ∈ Par}` is a basis of `Λ_ℚ`. -/
theorem exists_basis_psumPartFun_par :
    ∃ b : Module.Basis Par ℚ (symmetricFunctions ℚ),
      ∀ lam : Par, (b lam : MvPowerSeries ℕ ℚ) = psumPartFun ℚ lam.2 :=
  sorry

/-- Corollary 7.7.2 (p. 298): `p₁, p₂, …` are algebraically independent and generate `Λ_ℚ`,
`Λ_ℚ = ℚ[p₁, p₂, …]`. -/
theorem exists_algEquiv_psumFun :
    ∃ e : MvPolynomial ℕ+ ℚ ≃ₐ[ℚ] symmetricFunctions ℚ,
      ∀ n : ℕ+, (e (MvPolynomial.X n) : MvPowerSeries ℕ ℚ) = psumFun ℚ n :=
  sorry

end

section

open MvPowerSeries

/-- The exponential specialization (p. 304) is the homomorphism the book defines: `ex` is additive,
multiplicative and unital on `Λ̂` (the series invariant under every permutation of the
variables, `permInvariant ℚ`), `ex(p_1) = t`, `ex(p_n) = 0` for `n ≥ 2`, and on `Λ` it takes
values in `ℚ[t]`. -/
theorem expSpecialization_spec :
    (∀ f ∈ permInvariant ℚ, ∀ g ∈ permInvariant ℚ,
        expSpecialization (f + g) = expSpecialization f + expSpecialization g ∧
          expSpecialization (f * g) = expSpecialization f * expSpecialization g) ∧
      expSpecialization 1 = 1 ∧
      expSpecialization (psumFun ℚ 1) = PowerSeries.X ∧
      (∀ n, 2 ≤ n → expSpecialization (psumFun ℚ n) = 0) ∧
      ∀ f ∈ symmetricFunctions ℚ, ∃ P : Polynomial ℚ, expSpecialization f = P :=
  sorry

/-- Proposition 7.8.4(a), (7.25) (p. 304): for `f ∈ Λ̂` (a series invariant under every
permutation of the variables), `ex(f) = ∑_{n ≥ 0} [x_1 x_2 ⋯ x_n] f · tⁿ/n!`, where
`[x_1 ⋯ x_n] f` is the coefficient of the squarefree monomial `x_1 ⋯ x_n = X 0 ⋯ X (n - 1)`.
If `f = ∑_λ c_λ m_λ` this coefficient is `c_{⟨1ⁿ⟩}`, which is the book's "equivalently". -/
theorem expSpecialization_eq {f : MvPowerSeries ℕ ℚ} (hf : f ∈ permInvariant ℚ) :
    expSpecialization f =
      PowerSeries.mk fun n => coeff (onesExp n) f / (n.factorial : ℚ) :=
  sorry

/-- Proposition 7.8.4(b) (p. 304): for `λ ⊢ n`, `ex(m_λ) = tⁿ/n!` if `λ = ⟨1ⁿ⟩`, and `0`
otherwise. -/
theorem expSpecialization_monomialSymm (n : ℕ) (lam : n.Partition) :
    expSpecialization (monomialSymm ℚ lam) =
      if lam = onesPartition n then
        PowerSeries.C ((n.factorial : ℚ)⁻¹) * PowerSeries.X ^ n
      else 0 :=
  sorry

/-- Proposition 7.8.4(b), (7.26) (p. 304): for `λ ⊢ n`, `ex(p_λ) = tⁿ` if `λ = ⟨1ⁿ⟩`, and `0`
otherwise. -/
theorem expSpecialization_psumPart (n : ℕ) (lam : n.Partition) :
    expSpecialization (psumPartFun ℚ lam) =
      if lam = onesPartition n then PowerSeries.X ^ n else 0 :=
  sorry

/-- Proposition 7.8.4(b), (7.27) (p. 304): for `λ ⊢ n`,
`ex(h_λ) = ex(e_λ) = t^{|λ|}/(λ_1! λ_2! ⋯)`, the product over the parts of `λ`. -/
theorem expSpecialization_hsymmPart_and_esymmPart (n : ℕ) (lam : n.Partition) :
    expSpecialization (hsymmPartFun ℚ lam) =
        PowerSeries.C ((lam.parts.map fun i => (i.factorial : ℚ)).prod⁻¹) * PowerSeries.X ^ n ∧
      expSpecialization (esymmPartFun ℚ lam) =
        PowerSeries.C ((lam.parts.map fun i => (i.factorial : ℚ)).prod⁻¹) *
          PowerSeries.X ^ n :=
  sorry

/-- (7.29) (p. 306): for `f ∈ Λⁿ`, `ex_q(f) = (1 - q)ⁿ tⁿ ps(f)` in `ℚ[[q]][[t]]`, where
`ps(f) = f(1, q, q², …)` is the stable principal specialization. -/
theorem qExpSpecialization_eq_principalSpecialization {n : ℕ} {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctionsDeg ℚ n) :
    qExpSpecialization f =
      PowerSeries.C ((1 - PowerSeries.X : PowerSeries ℚ) ^ n * principalSpecialization ℚ f) *
        PowerSeries.X ^ n :=
  sorry

end

section

open MvPolynomial
variable (R : Type*) [CommRing R]

/-- Proposition 7.8.2(b), first claim (p. 302): if `λ' ∈ Par_n`, i.e. every part of `λ` is at
most `n`, then `ω_n(e_λ) = h_λ` in `Λ_n`, where `e_λ` and `h_λ` stand for their images
`r_n(e_λ)`, `r_n(h_λ)` in `n` variables: for every `x ∈ Λ_n` whose image in
`MvPowerSeries (Fin n) R` is `r_n(e_λ)`, the image of `ω_n(x)` is `r_n(h_λ)`. -/
theorem omegaFin_esymmPart (n : ℕ) {k : ℕ} (lam : k.Partition)
    (hlam : (partitionConjugate lam).parts.card ≤ n) (x : symmetricSubalgebra (Fin n) R)
    (hx : ((x : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
      restrictVars R n (esymmPartFun R lam)) :
    ((omegaFin R n x : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
      restrictVars R n (hsymmPartFun R lam) :=
  sorry

/-- Proposition 7.8.2(b), second claim (p. 302): `ω_n` is an algebra automorphism of `Λ_n`
(a bijective algebra endomorphism) and an involution, `ω_n ∘ ω_n = id`. -/
theorem bijective_omegaFin_and_comp_self (n : ℕ) :
    Function.Bijective (omegaFin R n) ∧
      (omegaFin R n).comp (omegaFin R n) = AlgHom.id R (symmetricSubalgebra (Fin n) R) :=
  sorry

/-- Proposition 7.8.2(b), third claim (p. 302): if `λ' ∈ Par_n`, i.e. every part of `λ` is at
most `n`, then `ω_n(p_λ) = ε_λ p_λ` in `Λ_n`, where `p_λ` stands for its image `r_n(p_λ)` in
`n` variables: for every `x ∈ Λ_n` whose image in `MvPowerSeries (Fin n) R` is `r_n(p_λ)`,
`ω_n(x) = ε_λ x`. -/
theorem omegaFin_psumPart (n : ℕ) {k : ℕ} (lam : k.Partition)
    (hlam : (partitionConjugate lam).parts.card ≤ n) (x : symmetricSubalgebra (Fin n) R)
    (hx : ((x : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
      restrictVars R n (psumPartFun R lam)) :
    omegaFin R n x = (partitionSign lam : R) • x :=
  sorry

end

section

open MvPowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology
variable (R : Type*) [CommRing R]

/-- Proposition 7.8.3, row `m_λ`, column `ps¹_n` (p. 303):
`ps¹_n(m_λ) = (n choose ℓ(λ)) · (ℓ(λ); m_1(λ), m_2(λ), …)`, the multinomial coefficient
`ℓ(λ)! / (m_1(λ)! m_2(λ)! ⋯)`, `m_i(λ)` the multiplicity of `i` in `λ`. -/
theorem evalOnes_monomialSymm (n : ℕ) {k : ℕ} (lam : k.Partition) :
    evalOnes R n (monomialSymm R lam) =
      ((n.choose lam.parts.card * Nat.multinomial lam.parts.toFinset lam.parts.count : ℕ) :
        R) :=
  sorry

/-- Proposition 7.8.3, row `p_λ`, column `ps¹_n` (p. 303): `ps¹_n(p_λ) = n^{ℓ(λ)}`. -/
theorem evalOnes_psumPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    evalOnes R n (psumPartFun R lam) = (n : R) ^ lam.parts.card :=
  sorry

/-- Proposition 7.8.3, row `e_λ`, column `ps¹_n` (p. 303): `ps¹_n(e_λ) = ∏_i (n choose λ_i)`,
the product over the parts `λ_i` of `λ` (ordinary binomial coefficients). -/
theorem evalOnes_esymmPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    evalOnes R n (esymmPartFun R lam) = (lam.parts.map fun i => ((n.choose i : ℕ) : R)).prod :=
  sorry

/-- Proposition 7.8.3, row `h_λ`, column `ps¹_n` (p. 303): `ps¹_n(h_λ) = ∏_i ((n multichoose λ_i))`,
the product over the parts `λ_i` of `λ`, `((n multichoose j)) = (n + j - 1 choose j)`. -/
theorem evalOnes_hsymmPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    evalOnes R n (hsymmPartFun R lam) =
      (lam.parts.map fun i => ((n.multichoose i : ℕ) : R)).prod :=
  sorry

end

section

open Finset
variable (R : Type*) [CommRing R]

/-- Proposition 7.8.3, row `p_λ`, column `ps_n` (p. 303):
`ps_n(p_λ) = ∏_{i=1}^{ℓ} (1 - q^{nλᵢ}) / (1 - q^{λᵢ})`, the fractions read in `ℚ[[q]]`. -/
theorem principalSpecializationFin_psumPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    (principalSpecializationFin ℚ n (psumPartFun ℚ lam) : PowerSeries ℚ) =
      (lam.parts.map fun i =>
        (1 - PowerSeries.X ^ (n * i)) * (1 - PowerSeries.X ^ i : PowerSeries ℚ)⁻¹).prod :=
  sorry

/-- Proposition 7.8.3, row `p_λ`, column `ps` (p. 303):
`ps(p_λ) = ∏_{i=1}^{ℓ} 1 / (1 - q^{λᵢ})` in `ℚ[[q]]`. -/
theorem principalSpecialization_psumPart {k : ℕ} (lam : k.Partition) :
    principalSpecialization ℚ (psumPartFun ℚ lam) =
      (lam.parts.map fun i => (1 - PowerSeries.X ^ i : PowerSeries ℚ)⁻¹).prod :=
  sorry

/-- Proposition 7.8.3, row `e_λ`, column `ps_n` (p. 303):
`ps_n(e_λ) = ∏ᵢ q^{(λᵢ choose 2)} (n choose λᵢ)_q`, with the `q`-binomial coefficients
`qBinom`. -/
theorem principalSpecializationFin_esymmPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    principalSpecializationFin R n (esymmPartFun R lam) =
      (lam.parts.map fun i => Polynomial.X ^ i.choose 2 * qBinom R n i).prod :=
  sorry

/-- Proposition 7.8.3, row `e_λ`, column `ps` (p. 303):
`ps(e_λ) = ∏ᵢ q^{(λᵢ choose 2)} / ((1 - q)(1 - q²) ⋯ (1 - q^{λᵢ}))` in `ℚ[[q]]`. -/
theorem principalSpecialization_esymmPart {k : ℕ} (lam : k.Partition) :
    principalSpecialization ℚ (esymmPartFun ℚ lam) =
      (lam.parts.map fun i => PowerSeries.X ^ i.choose 2 *
        (∏ j ∈ Icc 1 i, (1 - PowerSeries.X ^ j : PowerSeries ℚ))⁻¹).prod :=
  sorry

/-- Proposition 7.8.3, row `h_λ`, column `ps_n` (p. 303):
`ps_n(h_λ) = ∏ᵢ (n + λᵢ - 1 choose λᵢ)_q`, with the `q`-binomial coefficients `qBinom`. Every
part satisfies `λᵢ ≥ 1`, so `n + λᵢ - 1` is the integer of the book also for `n = 0`, where both
sides vanish unless `λ = ∅`. -/
theorem principalSpecializationFin_hsymmPart (n : ℕ) {k : ℕ} (lam : k.Partition) :
    principalSpecializationFin R n (hsymmPartFun R lam) =
      (lam.parts.map fun i => qBinom R (n + i - 1) i).prod :=
  sorry

/-- Proposition 7.8.3, row `h_λ`, column `ps` (p. 303):
`ps(h_λ) = ∏ᵢ 1 / ((1 - q)(1 - q²) ⋯ (1 - q^{λᵢ}))` in `ℚ[[q]]`. -/
theorem principalSpecialization_hsymmPart {k : ℕ} (lam : k.Partition) :
    principalSpecialization ℚ (hsymmPartFun ℚ lam) =
      (lam.parts.map fun i => (∏ j ∈ Icc 1 i, (1 - PowerSeries.X ^ j : PowerSeries ℚ))⁻¹).prod :=
  sorry

end

section

variable (R : Type*) [CommRing R]

/-- Proposition 7.8.2(a), the monomial basis (p. 302): the `r_n(m_λ)` for `λ ∈ Par_n`
(`ℓ(λ) ≤ n`) form a basis of `Λ_n`, the symmetric polynomials in `x_1, …, x_n`. -/
theorem exists_basis_restrictVars_monomialSymm (n : ℕ) :
    ∃ b : Module.Basis {lam : Par // lam.2.parts.card ≤ n} R
        (MvPolynomial.symmetricSubalgebra (Fin n) R),
      ∀ lam, ((b lam : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
        restrictVars R n (monomialSymm R lam.1.2) :=
  sorry

/-- Proposition 7.8.2(a), the power-sum basis (p. 302): over `ℚ`, the `r_n(p_λ)` for
`λ' ∈ Par_n` (every part of `λ` at most `n`) form a basis of `Λ_n`. -/
theorem exists_basis_restrictVars_psumPart (n : ℕ) :
    ∃ b : Module.Basis {lam : Par // (partitionConjugate lam.2).parts.card ≤ n} ℚ
        (MvPolynomial.symmetricSubalgebra (Fin n) ℚ),
      ∀ lam, ((b lam : MvPolynomial (Fin n) ℚ) : MvPowerSeries (Fin n) ℚ) =
        restrictVars ℚ n (psumPartFun ℚ lam.1.2) :=
  sorry

/-- Proposition 7.8.2(a), the complete homogeneous basis (p. 302): the `r_n(h_λ)` for
`λ' ∈ Par_n` (every part of `λ` at most `n`) form a basis of `Λ_n`. -/
theorem exists_basis_restrictVars_hsymmPart (n : ℕ) :
    ∃ b : Module.Basis {lam : Par // (partitionConjugate lam.2).parts.card ≤ n} R
        (MvPolynomial.symmetricSubalgebra (Fin n) R),
      ∀ lam, ((b lam : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
        restrictVars R n (hsymmPartFun R lam.1.2) :=
  sorry

/-- Proposition 7.8.2(a), the elementary basis (p. 302): the `r_n(e_λ)` for `λ' ∈ Par_n`
(every part of `λ` at most `n`) form a basis of `Λ_n`. -/
theorem exists_basis_restrictVars_esymmPart (n : ℕ) :
    ∃ b : Module.Basis {lam : Par // (partitionConjugate lam.2).parts.card ≤ n} R
        (MvPolynomial.symmetricSubalgebra (Fin n) R),
      ∀ lam, ((b lam : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
        restrictVars R n (esymmPartFun R lam.1.2) :=
  sorry

/-- Proposition 7.8.2(a), "Moreover" (p. 302): if `λ ∉ Par_n`, i.e. `ℓ(λ) > n`, then
`r_n(m_λ) = 0` and `r_n(e_{λ'}) = 0`. -/
theorem restrictVars_monomialSymm_eq_zero (n : ℕ) {k : ℕ} (lam : k.Partition)
    (hlam : ¬ lam.parts.card ≤ n) :
    restrictVars R n (monomialSymm R lam) = 0 ∧
      restrictVars R n (esymmPartFun R (partitionConjugate lam)) = 0 :=
  sorry

end

section

variable (R : Type*) [CommRing R]

/-- **Proposition 7.10.4.** Let `λ/μ` be a skew shape and `α` a weak composition. The number of
reverse SSYT of shape `λ/μ` and type `α` equals the number of SSYT of shape `λ/μ` and type `α`:
`K̂_{λ/μ, α} = K_{λ/μ, α}`. (The book assumes `λ/μ` a skew partition of `n` and `α` a weak
composition of `n`; off these hypotheses both sides are `0`.) -/
theorem reverseKostka_eq_skewKostka (lam μ : YoungDiagram) (α : ℕ →₀ ℕ) :
    reverseKostka lam μ α = skewKostka lam μ α :=
  sorry

/-- **Proposition 7.10.5** (first part). Let `λ, μ ⊢ n`. If `K_{λμ} ≠ 0`, then `μ ≤ λ` in
dominance order. -/
theorem dominanceLE_of_kostka_ne_zero {n : ℕ} {lam μ : n.Partition}
    (h : kostka (youngDiagramOf lam) (partitionExp μ) ≠ 0) : DominanceLE μ lam :=
  sorry

/-- **Proposition 7.10.5** ("Moreover"). For every partition `λ`, `K_{λλ} = 1`. -/
theorem kostka_self {n : ℕ} (lam : n.Partition) :
    kostka (youngDiagramOf lam) (partitionExp lam) = 1 :=
  sorry

/-- Linear orders of `Par(n)` extending dominance order exist: there is an injective
`r : Par(n) → ℕ` with `r μ ≤ r λ` whenever `μ ≤ λ` in dominance order. -/
theorem exists_injective_monotone_dominanceLE (n : ℕ) :
    ∃ r : n.Partition → ℕ, Function.Injective r ∧
      ∀ μ lam : n.Partition, DominanceLE μ lam → r μ ≤ r lam :=
  sorry

/-- **Corollary 7.10.6** ("In fact"). For every linear order of `Par(n)` extending dominance order,
given by an injective `r : Par(n) → ℕ` monotone for dominance, the matrix `(K_{λμ})` expressing
the `s_λ` in terms of the `m_μ` is lower triangular with `1`'s on the main diagonal:
`K_{λμ} = 0` when `λ` precedes `μ`, and `K_{λλ} = 1`. -/
theorem kostka_lowerUnitriangular {n : ℕ} (r : n.Partition → ℕ) (hr : Function.Injective r)
    (hmono : ∀ μ lam : n.Partition, DominanceLE μ lam → r μ ≤ r lam) :
    (∀ lam μ : n.Partition, r lam < r μ →
        kostka (youngDiagramOf lam) (partitionExp μ) = 0) ∧
      ∀ lam : n.Partition, kostka (youngDiagramOf lam) (partitionExp lam) = 1 :=
  sorry

/-- **Corollary 7.10.6** (first part). Over any commutative ring `R`, the Schur functions `s_λ`
with `λ ∈ Par(n)` form a basis of `Λⁿ_R`. -/
theorem exists_basis_schurFun (n : ℕ) :
    ∃ b : Module.Basis n.Partition R (symmetricFunctionsDeg R n),
      ∀ lam, (b lam : MvPowerSeries ℕ R) = schurFun R (youngDiagramOf lam) :=
  sorry

/-- **Corollary 7.10.6** ("so"). Over any commutative ring `R`, `{s_λ : λ ∈ Par}` is a basis of
`Λ_R`. -/
theorem exists_basis_schurFun_par :
    ∃ b : Module.Basis Par R (symmetricFunctions R),
      ∀ p : Par, (b p : MvPowerSeries ℕ R) = schurFun R (youngDiagramOf p.2) :=
  sorry

end

section

open MvPowerSeries
variable (R : Type*) [CommRing R]

/-- **Equation (7.30).** `⟨m_λ, h_μ⟩ = δ_{λμ}` for all `λ, μ ∈ Par` (`0` when `|λ| ≠ |μ|`): the
`m_λ` and the `h_μ` are dual bases. -/
theorem hallInner_monomialSymm_hsymmPartFun (p q : Par) :
    hallInner R (monomialSymm R p.2) (hsymmPartFun R q.2) = if p = q then 1 else 0 :=
  sorry

/-- The scalar product is an `R`-bilinear form on `Λ_R` (p. 306). -/
theorem exists_bilinForm_hallInner :
    ∃ B : LinearMap.BilinForm R (symmetricFunctions R),
      ∀ f g : symmetricFunctions R, B f g = hallInner R f g :=
  sorry

/-- The scalar product respects the grading (p. 306): if `f ∈ Λ^m_R`, `g ∈ Λ^n_R` and `m ≠ n`, then
`⟨f, g⟩ = 0`. -/
theorem hallInner_eq_zero_of_ne {m n : ℕ} {f g : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctionsDeg R m) (hg : g ∈ symmetricFunctionsDeg R n) (hmn : m ≠ n) :
    hallInner R f g = 0 :=
  sorry

/-- **Proposition 7.9.1.** The scalar product is symmetric: `⟨f, g⟩ = ⟨g, f⟩` for all
`f, g ∈ Λ_R`. -/
theorem hallInner_comm {f g : MvPowerSeries ℕ R} (hf : f ∈ symmetricFunctions R)
    (hg : g ∈ symmetricFunctions R) :
    hallInner R f g = hallInner R g f :=
  sorry

/-- **Lemma 7.9.2.** Let `u, v` be families such that, for every `n`, `(u_λ)_{λ ⊢ n}` and
`(v_λ)_{λ ⊢ n}` are bases of `Λ^n_R`. Then `u` and `v` are dual bases if and only if, for every
`n`, `∑_{λ ⊢ n} u_λ(x) v_λ(y)` is the homogeneous component of degree `2n` of
`∏_{i,j} (1 - x_i y_j)⁻¹`. -/
theorem areDualFamilies_iff (u v : ∀ n : ℕ, n.Partition → MvPowerSeries ℕ R)
    (hu : ∀ n, ∃ b : Module.Basis n.Partition R (symmetricFunctionsDeg R n),
      ∀ lam, (b lam : MvPowerSeries ℕ R) = u n lam)
    (hv : ∀ n, ∃ b : Module.Basis n.Partition R (symmetricFunctionsDeg R n),
      ∀ lam, (b lam : MvPowerSeries ℕ R) = v n lam) :
    AreDualFamilies R u v ↔ ∀ n : ℕ,
      ∑ lam : n.Partition, xVars R (u n lam) * yVars R (v n lam) =
        homogeneousComponent (2 * n) (cauchyKernel R) :=
  sorry

/-- **Proposition 7.9.3**, (7.34). Over `ℚ`, `⟨p_λ, p_μ⟩ = z_λ δ_{λμ}` for all `λ, μ ∈ Par`. -/
theorem hallInner_psumPartFun (p q : Par) :
    hallInner ℚ (psumPartFun ℚ p.2) (psumPartFun ℚ q.2) = if p = q then (zee p.2 : ℚ) else 0 :=
  sorry

/-- **Corollary 7.9.4.** The scalar product on `Λ_ℚ` is positive definite: `⟨f, f⟩ ≥ 0`, with
equality if and only if `f = 0`. -/
theorem hallInner_self_nonneg_and_eq_zero_iff {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctions ℚ) :
    0 ≤ hallInner ℚ f f ∧ (hallInner ℚ f f = 0 ↔ f = 0) :=
  sorry

/-- **Proposition 7.9.5.** The involution `ω` is an isometry: `⟨ωf, ωg⟩ = ⟨f, g⟩` for all
`f, g ∈ Λ_ℚ`. -/
theorem hallInner_omegaInvolution {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) :
    hallInner ℚ (omegaInvolution ℚ f) (omegaInvolution ℚ g) = hallInner ℚ f g :=
  sorry

end

section

open MvPowerSeries
variable (R : Type*) [CommRing R]

/-- The skew Schur function of shape `λ/∅` is the Schur function of shape `λ`
(Definition 7.10.1, p. 310: "If `μ = ∅` so `λ/μ = λ`"). -/
theorem skewSchurFun_bot (lam : YoungDiagram) : skewSchurFun R lam ⊥ = schurFun R lam :=
  sorry

/-- If `μ ⊄ λ` then `s_{λ/μ} = 0` (the convention of p. 337: "If `ν' ⊄ λ'` then this number
is `0`"). -/
theorem skewSchurFun_of_not_le {lam μ : YoungDiagram} (h : ¬ μ ≤ lam) :
    skewSchurFun R lam μ = 0 :=
  sorry

/-- **Theorem 7.10.2.** For any skew shape `λ/μ` (`μ ⊆ λ`), the skew Schur function `s_{λ/μ}` is
a symmetric function; it is homogeneous of degree `|λ/μ|`, i.e. `s_{λ/μ} ∈ Λ^{|λ/μ|}_R`. -/
theorem skewSchurFun_mem_symmetricFunctionsDeg {lam μ : YoungDiagram} (h : μ ≤ lam) :
    skewSchurFun R lam μ ∈ symmetricFunctionsDeg R (lam.cells \ μ.cells).card :=
  sorry

/-- **Equation (7.35).** For `λ ⊢ n`, `s_λ = ∑_{μ ⊢ n} K_{λμ} m_μ`. -/
theorem schurFun_eq_sum_kostka_smul_monomialSymm {n : ℕ} (lam : n.Partition) :
    schurFun R (youngDiagramOf lam) =
      ∑ μ : n.Partition, (kostka (youngDiagramOf lam) (partitionExp μ) : R) • monomialSymm R μ :=
  sorry

/-- **Equation (7.36).** If `ν ⊆ λ` and `|λ/ν| = n`, then
`s_{λ/ν} = ∑_{μ ⊢ n} K_{λ/ν,μ} m_μ`. -/
theorem skewSchurFun_eq_sum_skewKostka_smul_monomialSymm {lam ν : YoungDiagram} {n : ℕ}
    (h : ν ≤ lam) (hn : (lam.cells \ ν.cells).card = n) :
    skewSchurFun R lam ν =
      ∑ μ : n.Partition, (skewKostka lam ν (partitionExp μ) : R) • monomialSymm R μ :=
  sorry

end

section

open Finset

/-- **Proposition 7.10.3(a).** For `λ ⊢ n`, `f^λ` is the number of saturated chains
`∅ = λ⁰ ⋖ λ¹ ⋖ ⋯ ⋖ λⁿ = λ` in Young's lattice `Y`. -/
theorem numSYT_eq_numSatChains {n : ℕ} (lam : n.Partition) :
    numSYT (youngDiagramOf lam) = numSatChains YoungDiagram (youngDiagramOf lam) :=
  sorry

/-- **Proposition 7.10.3(b).** For `λ ⊢ n`, `f^λ = e(P_λ)`, the number of linear extensions of
the poset `P_λ` of the cells of `λ`, ordered componentwise as elements of `ℕ × ℕ` (the order
generated by "`t` lies directly to the right of or directly below `s`"). -/
theorem numSYT_eq_numLinearExtensions {n : ℕ} (lam : n.Partition) :
    numSYT (youngDiagramOf lam) = numLinearExtensions ↥(youngDiagramOf lam).cells :=
  sorry

/-- **Proposition 7.10.3(c), (d).** For `λ ⊢ n`, `f^λ` is the number of lattice permutations of
type `λ`; these are the voting sequences of (c), in which `A_i` gets `λ_i` votes and never
trails `A_{i+1}`. -/
theorem numSYT_eq_ncard_latticeWords {n : ℕ} (lam : n.Partition) :
    numSYT (youngDiagramOf lam) = (latticeWords lam).ncard :=
  sorry

/-- **Proposition 7.10.3(e).** For `λ ⊢ n`, `f^λ` is the number of lattice paths
`0 = v₀, v₁, …, vₙ = (λ₁, …, λ_ℓ)` with unit coordinate steps staying in the cone
`x₁ ≥ x₂ ≥ ⋯ ≥ x_ℓ ≥ 0`. -/
theorem numSYT_eq_ncard_conePaths {n : ℕ} (lam : n.Partition) :
    numSYT (youngDiagramOf lam) = (conePaths lam).ncard :=
  sorry

end

section

open MvPowerSeries MvPowerSeries.WithPiTopology

/-- **Theorem 7.12.1** (p. 322), the Cauchy identity (7.44):
`∏_{i,j} (1 - x_i y_j)⁻¹ = ∑_λ s_λ(x) s_λ(y)`, the sum over all partitions `λ`, converging in the
product topology. It holds for every topology on `R` (each coefficient is a finite sum), in
particular the discrete one. -/
theorem hasSum_schurFun_mul_schurFun (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun l : Par => xVars R (schurFun R (youngDiagramOf l.2)) *
      yVars R (schurFun R (youngDiagramOf l.2))) (cauchyKernel R) :=
  sorry

/-- **Corollary 7.12.2** (p. 322). The Schur functions are orthonormal:
`⟨s_λ, s_μ⟩ = δ_{λμ}` for all partitions `λ, μ`. -/
theorem hallInner_schurFun (R : Type*) [CommRing R] (l m : Par) :
    hallInner R (schurFun R (youngDiagramOf l.2)) (schurFun R (youngDiagramOf m.2)) =
      if l = m then 1 else 0 :=
  sorry

/-- An integral orthogonal matrix is a signed permutation matrix (p. 323, "it is easy to see"):
if `Mᵗ M = 1` for a square integer matrix `M`, there are a permutation `σ` and signs `s j = ±1`
with `M i j = s j` if `i = σ j` and `M i j = 0` otherwise. -/
theorem exists_signed_perm_of_transpose_mul_self_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : M.transpose * M = 1) :
    ∃ (σ : Equiv.Perm ι) (s : ι → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i j, M i j = if i = σ j then s j else 0 :=
  sorry

/-- **Corollary 7.12.3**, first equality (p. 323). For `μ, ν ⊢ n`,
`∑_{λ ⊢ n} K_{λμ} K_{λν} = N_{μν}`. -/
theorem sum_kostka_mul_kostka_eq_natMatrixCount {n : ℕ} (μ ν : n.Partition) :
    ∑ l : n.Partition, kostka (youngDiagramOf l) (partitionExp μ) *
        kostka (youngDiagramOf l) (partitionExp ν) =
      natMatrixCount (partitionExp μ) (partitionExp ν) :=
  sorry

/-- **Corollary 7.12.3**, second equality (p. 323). For `μ, ν ⊢ n`,
`∑_{λ ⊢ n} K_{λμ} K_{λν} = ⟨h_μ, h_ν⟩`. -/
theorem sum_kostka_mul_kostka_eq_hallInner (R : Type*) [CommRing R] {n : ℕ} (μ ν : n.Partition) :
    ((∑ l : n.Partition, kostka (youngDiagramOf l) (partitionExp μ) *
        kostka (youngDiagramOf l) (partitionExp ν) : ℕ) : R) =
      hallInner R (hsymmPartFun R μ) (hsymmPartFun R ν) :=
  sorry

/-- **Corollary 7.12.4** (p. 323), (7.46). For `μ ⊢ n`, `h_μ = ∑_{λ ⊢ n} K_{λμ} s_λ`; in other
words the transition matrix `M(h, s)` is the transpose of `M(s, m)`. -/
theorem hsymmPartFun_eq_sum_kostka_smul_schurFun (R : Type*) [CommRing R] {n : ℕ}
    (μ : n.Partition) :
    hsymmPartFun R μ =
      ∑ l : n.Partition, (kostka (youngDiagramOf l) (partitionExp μ) : R) •
        schurFun R (youngDiagramOf l) :=
  sorry

/-- **Corollary 7.12.5** (p. 324), (7.47). `h_1ⁿ = ∑_{λ ⊢ n} f^λ s_λ`. -/
theorem hsymmFun_one_pow_eq_sum_numSYT_smul_schurFun (R : Type*) [CommRing R] (n : ℕ) :
    hsymmFun R 1 ^ n =
      ∑ l : n.Partition, (numSYT (youngDiagramOf l) : R) • schurFun R (youngDiagramOf l) :=
  sorry

/-- **Corollary 7.12.6** (p. 324), also (7.43) (p. 321). `∑_{λ ⊢ n} (f^λ)² = n!`. -/
theorem sum_numSYT_sq_eq_factorial (n : ℕ) :
    ∑ l : n.Partition, numSYT (youngDiagramOf l) ^ 2 = n.factorial :=
  sorry

end

section

/-- The two-line array of an `ℕ`-matrix (p. 318, "it is easily seen"): `twoLineArray A` is in
lexicographic order ((7.38)(a), (b)) and contains each `(i, j)` exactly `A (i, j)` times
((7.38)(c)); conversely every lexicographically ordered list of pairs is `twoLineArray A` for a
unique `A`. -/
theorem twoLineArray_spec :
    (∀ A : ℕ × ℕ →₀ ℕ, (twoLineArray A).Pairwise (fun p q => toLex p ≤ toLex q) ∧
      ∀ p, (twoLineArray A).count p = A p) ∧
    ∀ w : List (ℕ × ℕ), w.Pairwise (fun p q => toLex p ≤ toLex q) →
      ∃! A : ℕ × ℕ →₀ ℕ, twoLineArray A = w :=
  sorry

/-- **Theorem 7.11.5** (p. 319), the RSK bijection. RSK sends every `ℕ`-matrix of finite support
to a pair `(P, Q)` of semistandard Young tableaux of the same shape, and every such pair comes
from exactly one `ℕ`-matrix. -/
theorem rsk_bijective :
    (∀ A : ℕ × ℕ →₀ ℕ, ∃ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ),
      rsk A = (ssytRows P, ssytRows Q)) ∧
    ∀ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ),
      ∃! A : ℕ × ℕ →₀ ℕ, rsk A = (ssytRows P, ssytRows Q) :=
  sorry

/-- **Theorem 7.11.5**, (7.41) and (7.42) (p. 319). If `A ↦ (P, Q)` under RSK, then `j` occurs in
`P` exactly `∑_i a_{ij}` times and `i` occurs in `Q` exactly `∑_j a_{ij}` times:
`type(P) = col(A)` and `type(Q) = row(A)`. -/
theorem tabContent_of_rsk_eq (A : ℕ × ℕ →₀ ℕ) {μ : YoungDiagram}
    (P Q : SemistandardYoungTableau μ) (h : rsk A = (ssytRows P, ssytRows Q)) :
    (∀ j, tabContent P j = colSums A j) ∧ ∀ i, tabContent Q i = rowSums A i :=
  sorry

/-- RSK on permutations (p. 321). RSK sends the permutation matrix of `w ∈ 𝔖_n` to a pair of
standard Young tableaux of the same shape `λ ⊢ n`, and every such pair comes from exactly one
`w ∈ 𝔖_n`. -/
theorem rsk_permNatMatrix (n : ℕ) :
    (∀ w : Equiv.Perm (Fin n), ∃ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ),
      μ.cells.card = n ∧ IsStandardTableau P ∧ IsStandardTableau Q ∧
        rsk (permNatMatrix w) = (ssytRows P, ssytRows Q)) ∧
    ∀ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ), μ.cells.card = n →
      IsStandardTableau P → IsStandardTableau Q →
        ∃! w : Equiv.Perm (Fin n), rsk (permNatMatrix w) = (ssytRows P, ssytRows Q) :=
  sorry

/-- **Lemma 7.11.6** (pp. 321-322), standardization commutes with RSK. Let `w = w_A` have
bottom line `j_0, …, j_{n-1}` and top line `i_0, …, i_{n-1}`, and let `w̃_A ↦ (P̃, Q̃)` under
RSK. Replacing each entry `j̃_k` of `P̃` by `j_k` and each entry `k` of `Q̃` by `i_k` gives the
RSK pair of `w_A`. -/
theorem rskList_twoLineArray_eq_relabel (A : ℕ × ℕ →₀ ℕ) :
    rskList (twoLineArray A) =
      ((rskList (standardize (twoLineArray A))).1.map (List.map fun v =>
          ((twoLineArray A).map Prod.snd).getD
            ((stdWord ((twoLineArray A).map Prod.snd)).idxOf v) 0),
        (rskList (standardize (twoLineArray A))).2.map (List.map fun k =>
          ((twoLineArray A).map Prod.fst).getD k 0)) :=
  sorry

end

section

/-- **Lemma 7.11.2(a)** (p. 317). The insertion path of `P ← k` moves weakly to the left: if
`(r, s)` and `(r + 1, t)` lie on `I(P ← k)`, then `t ≤ s`. -/
theorem le_of_mem_insertionPath_succ {μ : YoungDiagram} (P : SemistandardYoungTableau μ)
    (k r s t : ℕ) (hs : (r, s) ∈ insertionPath (ssytRows P) k)
    (ht : (r + 1, t) ∈ insertionPath (ssytRows P) k) : t ≤ s :=
  sorry

/-- **Lemma 7.11.2(b)** (p. 317). Let `j ≤ k`. The insertion path of `(P ← j) ← k` lies strictly
to the right of that of `P ← j` (if `(r, s) ∈ I(P ← j)` and `(r, t) ∈ I((P ← j) ← k)` then
`s < t`), and it does not extend below it: `#I((P ← j) ← k) ≤ #I(P ← j)`. -/
theorem insertionPath_rowInsert_right_and_length_le {μ : YoungDiagram}
    (P : SemistandardYoungTableau μ) {j k : ℕ} (hjk : j ≤ k) :
    (∀ r s t, (r, s) ∈ insertionPath (ssytRows P) j →
      (r, t) ∈ insertionPath (rowInsert (ssytRows P) j) k → s < t) ∧
    (insertionPath (rowInsert (ssytRows P) j) k).length ≤
      (insertionPath (ssytRows P) j).length :=
  sorry

/-- **Corollary 7.11.3** (p. 317). If `P` is a semistandard Young tableau, then so is `P ← k`:
its row list is that of a semistandard tableau `P'` of some shape `ν`. -/
theorem exists_rowInsert_ssytRows_eq {μ : YoungDiagram} (P : SemistandardYoungTableau μ) (k : ℕ) :
    ∃ (ν : YoungDiagram) (P' : SemistandardYoungTableau ν),
      rowInsert (ssytRows P) k = ssytRows P' :=
  sorry

/-- The shape of `P ← k` is the shape of `P` plus one cell, the last cell `newCell` of the
insertion path (presupposed by step (b) of the RSK algorithm, p. 318). -/
theorem rowInsert_shape {μ ν : YoungDiagram} (P : SemistandardYoungTableau μ)
    (P' : SemistandardYoungTableau ν) (k : ℕ) (h : rowInsert (ssytRows P) k = ssytRows P') :
    newCell (ssytRows P) k ∉ μ ∧ ν.cells = insert (newCell (ssytRows P) k) μ.cells :=
  sorry

end

section

open MvPowerSeries Finsupp
open scoped MvPowerSeries.WithPiTopology
noncomputable section

/-- The dual RSK algorithm is a bijection (Theorem 7.14.2, p. 332): every `(0,1)`-matrix `A` of
finite support has `A →RSK* (P, Q)` with `Pᵗ` and `Q` SSYT and `sh(P) = sh(Q) = μ` (that is,
`P = ssytCols T` for an SSYT `T` of shape `μᵗ` and `Q` an SSYT of shape `μ`), and every such pair
`(P, Q)` comes from exactly one `(0,1)`-matrix of finite support. -/
theorem rskStar_bijective :
    (∀ A : ℕ × ℕ →₀ ℕ, IsZeroOneMatrix A →
      ∃ (μ : YoungDiagram) (T : SemistandardYoungTableau μ.transpose)
        (Q : SemistandardYoungTableau μ), rskStar A = (ssytCols T, ssytRows Q)) ∧
    ∀ (μ : YoungDiagram) (T : SemistandardYoungTableau μ.transpose)
      (Q : SemistandardYoungTableau μ),
      ∃! A : ℕ × ℕ →₀ ℕ, IsZeroOneMatrix A ∧ rskStar A = (ssytCols T, ssytRows Q) :=
  sorry

/-- The contents under the dual RSK algorithm (Theorem 7.14.2, "Moreover", p. 332): if
`A →RSK* (P, Q)` with `P = ssytCols T` and `Q` read by rows, then `col(A) = type(P)` and
`row(A) = type(Q)` (`type(P)` is the type of `T`, since `P` and `T` have the same entries). The
book states this for `(0,1)`-matrices; it holds for every `ℕ`-matrix of finite support, since row
insertion keeps the multiset of entries. -/
theorem tabContent_eq_colSums_and_rowSums_of_rskStar_eq {A : ℕ × ℕ →₀ ℕ} {μ : YoungDiagram}
    {T : SemistandardYoungTableau μ.transpose} {Q : SemistandardYoungTableau μ}
    (h : rskStar A = (ssytCols T, ssytRows Q)) :
    (∀ j, tabContent T j = colSums A j) ∧ ∀ i, tabContent Q i = rowSums A i :=
  sorry

/-- The dual Cauchy identity (Theorem 7.14.3, p. 332): `∏_{i,j} (1 + x_i y_j) =
∑_{λ ∈ Par} s_λ(x) s_{λ'}(y)`, the sum converging coefficientwise, over any commutative ring
with any topology. The product is the coefficientwise `dualCauchyKernel R`. -/
theorem hasSum_schurFun_mul_schurFun_transpose_dualCauchyKernel (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    HasSum (fun l : Par => xVars R (schurFun R (youngDiagramOf l.2)) *
      yVars R (schurFun R (youngDiagramOf l.2).transpose)) (dualCauchyKernel R) :=
  sorry

end
end

section

open MvPowerSeries Finsupp
open scoped MvPowerSeries.WithPiTopology
noncomputable section
section OmegaY
variable (R : Type*) [CommRing R]

/-- Lemma 7.14.4 (p. 332): `ω_y ∏_{i,j} (1 - x_i y_j)⁻¹ = ∏_{i,j} (1 + x_i y_j)`, over any
commutative ring. "Regard the `x_i` as constants" is read coefficientwise in `x` (the reading
OD19 / E9 of the Chapter 7 interface): for every `α` the `x^α`-coefficient of the Cauchy kernel
is a symmetric function of `y` (it is `h_α(y)`), and `ω_y` of the Cauchy kernel, computed on
these coefficients, is the dual Cauchy kernel. -/
theorem coeffX_cauchyKernel_mem_and_omegaY_cauchyKernel :
    (∀ α : ℕ →₀ ℕ, coeffX R α (cauchyKernel R) ∈ symmetricFunctions R) ∧
      omegaY R (cauchyKernel R) = dualCauchyKernel R :=
  sorry

/-- `ω s_λ = s_{λ'}` for every shape `λ` (Theorem 7.14.5, p. 333), over any commutative ring;
`λ'` is the transposed diagram. -/
theorem omegaInvolution_schurFun (lam : YoungDiagram) :
    omegaInvolution R (schurFun R lam) = schurFun R lam.transpose :=
  sorry

end OmegaY
end
end

section

open Finsupp
noncomputable section

/-- **Theorem 7.13.5** (p. 328). For `w ∈ 𝔖_n`, RSK applied to (the permutation matrix of) `w`
gives the pair `(P_w, Q_w)` of tableaux read off the rightmost column and the top row of the
growth diagram `𝒢_w`. -/
theorem rsk_permNatMatrix_eq_growth {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rsk (permNatMatrix w) = (growthP w, growthQ w) :=
  sorry

end
end

section

open Finset

/-- Lemma 7.13.3 (p. 325): the map `φ : I(A) → I(Aᵗ)`, `φ(ab) = ba`, is an isomorphism of posets.
(The book states it when `w_A` has distinct `u`'s and `v`'s; it holds for every `A`.) -/
theorem exists_orderIso_inversionPoset_transposeMat (A : ℕ × ℕ →₀ ℕ) :
    ∃ φ : InversionPoset A ≃o InversionPoset (transposeMat A),
      ∀ p : InversionPoset A, (φ p).1 = p.1.swap :=
  sorry

/-- Since each `Iᵢ` is an antichain of `I(A)`, its elements can be labelled as in (7.48) so that
(7.49) `u_{i1} < ⋯ < u_{in_i}` and `v_{i1} > ⋯ > v_{in_i}` (p. 325): if `w_A` has distinct `u`'s
and `v`'s, the list `invLayerList A.support i` has strictly increasing first and strictly
decreasing second coordinates. -/
theorem pairwise_invLayerList {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A) (i : ℕ) :
    (invLayerList A.support i).Pairwise fun p q => p.1 < q.1 ∧ q.2 < p.2 :=
  sorry

/-- Lemma 7.13.4, first row of `P` (p. 325): if `w_A` has distinct `u`'s and `v`'s, the antichains
`I₁, …, I_d` are labelled as in (7.49) and `A →RSK (P, Q)`, then the first row of `P` is
`v_{1n₁} v_{2n₂} ⋯ v_{dn_d}`, the last (smallest) `v` of each antichain. -/
theorem rsk_fst_head_eq_invLayerList {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A) :
    (rsk A).1.headD [] = (List.range (numInvLayers A.support)).map
      fun i => ((invLayerList A.support i).getLastD (0, 0)).2 :=
  sorry

/-- Lemma 7.13.4, first row of `Q` (p. 325): if `w_A` has distinct `u`'s and `v`'s, the antichains
`I₁, …, I_d` are labelled as in (7.49) and `A →RSK (P, Q)`, then the first row of `Q` is
`u_{11} u_{21} ⋯ u_{d1}`, the first (smallest) `u` of each antichain. -/
theorem rsk_snd_head_eq_invLayerList {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A) :
    (rsk A).2.headD [] = (List.range (numInvLayers A.support)).map
      fun i => ((invLayerList A.support i).headD (0, 0)).1 :=
  sorry

/-- Lemma 7.13.4, "Moreover" (p. 325): if `w_A` has distinct `u`'s and `v`'s and its column
`(u_k, v_k)` lies in the antichain `Iᵢ`, then in the RSK algorithm `v_k` is inserted into the
`i`-th column of the first row of `P(k - 1)`: the insertion path of `v_k` into the tableau built
from the earlier columns starts in row `0`, column `i - 1`. Here the column has the `0`-based index
`k`, the antichain is `invLayer A.support i` (the book's `I_{i+1}`) and the column of the first
row is `0`-based. -/
theorem insertionPath_head_eq_of_mem_invLayer {A : ℕ × ℕ →₀ ℕ} (hA : HasDistinctTwoLineEntries A)
    {k i : ℕ} (hk : k < (twoLineArray A).length)
    (hi : (twoLineArray A)[k] ∈ invLayer A.support i) :
    (insertionPath (rskList ((twoLineArray A).take k)).1 (twoLineArray A)[k].2).head? =
      some (0, i) :=
  sorry

end

section

open MvPowerSeries

/-- If `A` is an `ℕ`-matrix of finite support and `A →RSK (P, Q)`, then `Aᵗ →RSK (Q, P)`
(Theorem 7.13.1, p. 324). -/
theorem rsk_transposeMat (A : ℕ × ℕ →₀ ℕ) : rsk (transposeMat A) = (rsk A).swap :=
  sorry

/-- If `A` is an `ℕ`-matrix of finite support and `A →RSK (P, Q)`, then `A` is symmetric
(`A = Aᵗ`) if and only if `P = Q` (Corollary 7.13.6, p. 330). -/
theorem transposeMat_eq_self_iff_rsk_fst_eq_snd (A : ℕ × ℕ →₀ ℕ) :
    transposeMat A = A ↔ (rsk A).1 = (rsk A).2 :=
  sorry

/-- Let `α = (α₁, α₂, …)` with `αᵢ ∈ ℕ` and `∑ αᵢ < ∞` (here `α : ℕ →₀ ℕ`, `α i` the book's
`α_{i+1}`). The map `A ↦ P`, where `A = Aᵗ →RSK (P, P)`, is a bijection from the symmetric
`ℕ`-matrices with `row(A) = α` to the SSYT of type `α`: every symmetric `A` with `row(A) = α` has
`A →RSK (P, P)` for an SSYT `P` of type `α`, and every SSYT `P` of type `α` is the insertion tableau
of exactly one symmetric `A` with `row(A) = α` (Corollary 7.13.7, p. 330). -/
theorem rsk_symmetric_rowSums_bijective (α : ℕ →₀ ℕ) :
    (∀ A : ℕ × ℕ →₀ ℕ, transposeMat A = A → rowSums A = α →
      ∃ (μ : YoungDiagram) (P : SemistandardYoungTableau μ),
        (∀ k, tabContent P k = α k) ∧ rsk A = (ssytRows P, ssytRows P)) ∧
    ∀ (μ : YoungDiagram) (P : SemistandardYoungTableau μ), (∀ k, tabContent P k = α k) →
      ∃! A : ℕ × ℕ →₀ ℕ, transposeMat A = A ∧ rowSums A = α ∧ (rsk A).1 = ssytRows P :=
  sorry

end

section

open MvPowerSeries
section SchurSum
open scoped MvPowerSeries.WithPiTopology
variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- The identity (7.52), `1 / (∏ᵢ (1 - xᵢ) · ∏_{i<j} (1 - xᵢxⱼ)) = ∑_{λ ∈ Par} s_λ(x)`, stated
without inverses: the products `∏ᵢ (1 - xᵢ)` and `∏_{i<j} (1 - xᵢxⱼ)` and the sum
`∑_{λ ∈ Par} s_λ` converge, and the product of the three is `1` (Corollary 7.13.8, p. 330).
Coefficients in any commutative ring `R` with a Hausdorff topology, with the topology of
coefficientwise convergence. -/
theorem tprod_one_sub_X_mul_tprod_mul_tsum_schurFun_eq_one [T2Space R] :
    Multipliable (fun i : ℕ => (1 - X i : MvPowerSeries ℕ R)) ∧
      Multipliable (fun p : {p : ℕ × ℕ // p.1 < p.2} =>
        (1 - X p.1.1 * X p.1.2 : MvPowerSeries ℕ R)) ∧
      Summable (fun l : Par => schurFun R (youngDiagramOf l.2)) ∧
      (∏' i : ℕ, (1 - X i : MvPowerSeries ℕ R)) *
          (∏' p : {p : ℕ × ℕ // p.1 < p.2}, (1 - X p.1.1 * X p.1.2 : MvPowerSeries ℕ R)) *
          (∑' l : Par, schurFun R (youngDiagramOf l.2)) = 1 :=
  sorry

end SchurSum
end

section

open MvPowerSeries

/-- The transpose of the permutation matrix of `w ∈ 𝔖_n` is the permutation matrix of `w⁻¹`
(proof of Corollary 7.13.9, p. 331: so the permutation matrix of `w` is symmetric iff
`w² = 1`). -/
theorem transposeMat_permNatMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) :
    transposeMat (permNatMatrix w) = permNatMatrix w⁻¹ :=
  sorry

/-- `∑_{λ ⊢ n} f^λ = #{w ∈ 𝔖_n : w² = 1}`, the number of involutions in `𝔖_n`
(Corollary 7.13.9, pp. 330-331). -/
theorem sum_numSYT_eq_card_involutions (n : ℕ) :
    ∑ l : n.Partition, numSYT (youngDiagramOf l) =
      Fintype.card {w : Equiv.Perm (Fin n) // w * w = 1} :=
  sorry

end

section

open MvPolynomial
variable (R : Type*) [CommRing R] {n : ℕ}

/-- The alternant is a determinant: `a_α = det(x_i^{α_j})_{i,j=1}^n` (p. 334; the Lean indices
`i, j` are the book's shifted by one). At `α = λ + δ` this is (7.54). -/
theorem alternant_eq_det (α : Fin n → ℕ) :
    alternant R α = (Matrix.of fun i j : Fin n => (X i : MvPolynomial (Fin n) R) ^ α j).det :=
  sorry

/-- The alternant is skew-symmetric (p. 334): for every permutation `σ` of the variables,
(a) renaming `x_i ↦ x_{σ(i)}` multiplies `a_α` by `ε_σ`, and (b) permuting the exponent vector
does the same, `a_{α ∘ σ} = ε_σ a_α`. -/
theorem rename_alternant_and_alternant_comp (α : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    rename σ (alternant R α) = ((Equiv.Perm.sign σ : ℤ) : R) • alternant R α ∧
      alternant R (α ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : R) • alternant R α :=
  sorry

/-- The alternant `a_α` vanishes unless all the `α_i` are distinct (p. 334). -/
theorem alternant_eq_zero_of_not_injective {α : Fin n → ℕ} (hα : ¬ Function.Injective α) :
    alternant R α = 0 :=
  sorry

/-- **(7.55)**, the Vandermonde determinant: `a_δ = ∏_{1 ≤ i < j ≤ n} (x_i - x_j)` for
`δ = (n - 1, n - 2, …, 1, 0)` (p. 334; the Lean indices are the book's shifted by one). -/
theorem alternant_staircase_eq_prod :
    alternant R (staircase n) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin n) R) - X j) :=
  sorry

/-- For strictly decreasing exponent vectors `α` and `β`, the coefficient of `x^β` in the
alternant `a_α` is `1` if `α = β` and `0` otherwise (the step `c_λ = [x^{λ+δ}] a_δ f` of the
proof of Corollary 7.15.2, p. 336). -/
theorem coeff_alternant_of_strictAnti {α β : Fin n → ℕ} (hα : StrictAnti α) (hβ : StrictAnti β) :
    (alternant R α).coeff (Finsupp.equivFunOnFinite.symm β) = if α = β then 1 else 0 :=
  sorry

end

section

variable (R : Type*) [CommRing R]

/-- The Schur polynomial `s_λ(x_1, …, x_n)` is a polynomial (p. 335): read as a power series in
`n` variables, it is the restriction `r_n(s_λ) = s_λ(x_1, …, x_n, 0, 0, …)` of the Schur
function `s_λ`. -/
theorem coe_schurPoly (n : ℕ) (lam : YoungDiagram) :
    (schurPoly R n lam : MvPowerSeries (Fin n) R) = restrictVars R n (schurFun R lam) :=
  sorry

/-- `s_λ(x_1, …, x_n) = 0` if `ℓ(λ) > n` (p. 336): the restriction of the Schur function `s_λ`
to `n` variables vanishes when `λ` has more than `n` rows. -/
theorem restrictVars_schurFun_eq_zero {n : ℕ} {lam : YoungDiagram} (hlam : n < lam.colLen 0) :
    restrictVars R n (schurFun R lam) = 0 :=
  sorry

/-- **Theorem 7.15.1** (the bialternant formula, p. 335). If `ℓ(λ) ≤ n`, then
`a_{λ+δ}/a_δ = s_λ(x_1, …, x_n)`; stated as the product `a_{λ+δ} = a_δ · s_λ(x_1, …, x_n)`,
over any commutative ring. -/
theorem alternant_shiftedRows_eq_mul_schurPoly {n : ℕ} {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) :
    alternant R (shiftedRows n lam) = alternant R (staircase n) * schurPoly R n lam :=
  sorry

end

section

variable (R : Type*) [CommRing R]

/-- **Theorem 7.16.1**, the Jacobi-Trudi identity (7.68) (p. 342): if `ℓ(λ) ≤ n` and `μ ⊆ λ`, then
`s_{λ/μ} = det(h_{λ_i - μ_j - i + j})_{i,j=1}^n`, with `h_0 = 1` and `h_k = 0` for `k < 0`. The Lean
indices `i, j` are the book's shifted by one, so the `(i, j)` entry is
`h_{λ_{i+1} - μ_{j+1} - i + j}`. -/
theorem skewSchurFun_eq_det_hsymmInt {n : ℕ} (lam mu : YoungDiagram) (hlam : lam.colLen 0 ≤ n)
    (hmu : mu ≤ lam) :
    skewSchurFun R lam mu =
      (Matrix.of fun i j : Fin n =>
        hsymmInt R ((lam.rowLen i : ℤ) - mu.rowLen j - (i : ℕ) + (j : ℕ))).det :=
  sorry

/-- **Corollary 7.16.2**, the dual Jacobi-Trudi identity (7.70) (p. 344): if `μ ⊆ λ` and
`λ_1 ≤ n`, then `s_{λ/μ} = det(e_{λ'_i - μ'_j - i + j})_{i,j=1}^n`, with `e_0 = 1` and `e_k = 0`
for `k < 0`. The Lean indices `i, j` are the book's shifted by one, so the `(i, j)` entry is
`e_{λ'_{i+1} - μ'_{j+1} - i + j}`, and `λ'_{i+1}` is the length of column `i` of `λ`. -/
theorem skewSchurFun_eq_det_esymmInt {n : ℕ} (lam mu : YoungDiagram) (hlam : lam.rowLen 0 ≤ n)
    (hmu : mu ≤ lam) :
    skewSchurFun R lam mu =
      (Matrix.of fun i j : Fin n =>
        esymmInt R ((lam.colLen i : ℤ) - mu.colLen j - (i : ℕ) + (j : ℕ))).det :=
  sorry

end

section

/-- The Littlewood-Richardson coefficient as a scalar product with a skew Schur function (p. 338):
`c^λ_{μν} = ⟨s_λ, s_μ s_ν⟩ = ⟨s_{λ/ν}, s_μ⟩ = ⟨s_{λ/μ}, s_ν⟩`, for all shapes `λ`, `μ`, `ν`. -/
theorem lrCoeff_eq_hallInner_skewSchurFun (lam mu nu : YoungDiagram) :
    lrCoeff lam mu nu = hallInner ℚ (skewSchurFun ℚ lam nu) (schurFun ℚ mu) ∧
      lrCoeff lam mu nu = hallInner ℚ (skewSchurFun ℚ lam mu) (schurFun ℚ nu) :=
  sorry

/-- The Littlewood-Richardson coefficient `c^λ_{μν}` is an integer (p. 338). -/
theorem exists_lrCoeff_eq_intCast (lam mu nu : YoungDiagram) :
    ∃ c : ℤ, lrCoeff lam mu nu = c :=
  sorry

/-- The first line of (7.64) (p. 338): `s_μ s_ν = ∑_λ c^λ_{μν} s_λ`, the sum over the partitions
`λ ⊢ |μ| + |ν|` (every other `c^λ_{μν}` is `0`). -/
theorem schurFun_mul_schurFun_eq_sum_lrCoeff_smul (mu nu : YoungDiagram) :
    schurFun ℚ mu * schurFun ℚ nu =
      ∑ lam : (mu.cells.card + nu.cells.card).Partition,
        lrCoeff (youngDiagramOf lam) mu nu • schurFun ℚ (youngDiagramOf lam) :=
  sorry

/-- The third line of (7.64) (p. 338): `s_{λ/μ} = ∑_ν c^λ_{μν} s_ν`, the sum over the partitions
`ν ⊢ |λ| - |μ|` (every other `c^λ_{μν}` is `0`). When `|μ| > |λ|` both sides are `0`: the sum
is over `ν = ∅` and `c^λ_{μ∅} = ⟨s_λ, s_μ⟩ = 0`. -/
theorem skewSchurFun_eq_sum_lrCoeff_smul' (lam mu : YoungDiagram) :
    skewSchurFun ℚ lam mu =
      ∑ nu : (lam.cells.card - mu.cells.card).Partition,
        lrCoeff lam mu (youngDiagramOf nu) • schurFun ℚ (youngDiagramOf nu) :=
  sorry

end

section

variable (R : Type*) [CommRing R]

open scoped Classical in
/-- **Theorem 7.15.7** (Pieri's rule, (7.65), p. 339). `s_ν s_n = ∑_λ s_λ`, summed over all
partitions `λ` such that `λ/ν` is a horizontal strip of size `n`; here `s_n` is the Schur
function of the one-part partition `(n)`. Such a `λ` is a partition of `|ν| + n`, and a
horizontal strip `λ/ν` with `λ ⊢ |ν| + n` has size `n`, so the sum runs over the partitions of
`|ν| + n`. Stated over any commutative ring. -/
theorem schurFun_mul_schurFun_indiscrete (nu : YoungDiagram) (n : ℕ) :
    schurFun R nu * schurFun R (youngDiagramOf (Nat.Partition.indiscrete n)) =
      ∑ lam : (nu.cells.card + n).Partition with IsHorizontalStrip nu (youngDiagramOf lam),
        schurFun R (youngDiagramOf lam) :=
  sorry

open scoped Classical in
/-- **Corollary 7.15.9** (the skew Pieri rule, p. 340). `s_{λ/n} = ∑_ν s_ν`, where `ν` ranges
over all partitions `ν ⊆ λ` for which `λ/ν` is a horizontal strip of size `n`; here `n` is the
one-part partition `(n)`. Such a `ν` is a partition of `|λ| - n`, so the sum runs over the
partitions of `|λ| - n`. The size condition is part of the sum: since `|λ| - n` is truncated
subtraction, without it `λ = (1)`, `n = 2` would give `s_{(1)/(2)} = 0` on the left and
`s_∅ = 1` on the right. Stated over any commutative ring. -/
theorem skewSchurFun_indiscrete (lam : YoungDiagram) (n : ℕ) :
    skewSchurFun R lam (youngDiagramOf (Nat.Partition.indiscrete n)) =
      ∑ nu : (lam.cells.card - n).Partition with
        IsHorizontalStrip (youngDiagramOf nu) lam ∧
          (lam.cells \ (youngDiagramOf nu).cells).card = n,
        schurFun R (youngDiagramOf nu) :=
  sorry

end

section

open MvPolynomial

/-- A scalar product `⟨ , ⟩_n` exists (p. 336): some bilinear form on polynomials in `n`
variables makes the Schur polynomials `s_λ(x_1, …, x_n)`, `ℓ(λ) ≤ n`, orthonormal. -/
theorem exists_isSchurScalarProduct (n : ℕ) :
    ∃ B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ), IsSchurScalarProduct n B :=
  sorry

/-- **Corollary 7.15.2** (p. 336). If `f ∈ Λ_n`, `ℓ(λ) ≤ n` and `δ = (n - 1, n - 2, …, 1, 0)`,
then `⟨f, s_λ⟩_n = [x^{λ+δ}] a_δ f`, the coefficient of `x^{λ+δ}` in `a_δ f`. -/
theorem IsSchurScalarProduct.apply_schurPoly {n : ℕ}
    {B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ)} (hB : IsSchurScalarProduct n B)
    {f : MvPolynomial (Fin n) ℚ} (hf : f ∈ symmetricSubalgebra (Fin n) ℚ) {lam : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) :
    B f (schurPoly ℚ n lam) =
      coeff (Finsupp.equivFunOnFinite.symm (shiftedRows n lam))
        (alternant ℚ (staircase n) * f) :=
  sorry

end

section

open MvPowerSeries
variable {R : Type*} [CommRing R]

/-- **Corollary 7.15.3**, (7.59) (p. 337). For a shape `ν` and a partition `μ ⊢ m`,
`s_ν e_μ = ∑_{λ ⊢ |ν| + m} K_{λ'/ν', μ} s_λ`, over any commutative ring. -/
theorem schurFun_mul_esymmPartFun (nu : YoungDiagram) {m : ℕ} (μ : m.Partition) :
    schurFun R nu * esymmPartFun R μ =
      ∑ lam : (nu.cells.card + m).Partition,
        (skewKostka (youngDiagramOf lam).transpose nu.transpose (partitionExp μ) : R) •
          schurFun R (youngDiagramOf lam) :=
  sorry

/-- **Theorem 7.15.4** (p. 337). For every `f ∈ Λ` and all shapes `λ`, `ν`,
`⟨f s_ν, s_λ⟩ = ⟨f, s_{λ/ν}⟩`. -/
theorem hallInner_mul_schurFun {f : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (lam nu : YoungDiagram) :
    hallInner ℚ (f * schurFun ℚ nu) (schurFun ℚ lam) = hallInner ℚ f (skewSchurFun ℚ lam nu) :=
  sorry

/-- (7.60) (Theorem 7.15.4, p. 337). For all shapes `λ`, `μ`, `ν`,
`⟨s_μ s_ν, s_λ⟩ = ⟨s_μ, s_{λ/ν}⟩`. -/
theorem hallInner_schurFun_mul_schurFun (lam mu nu : YoungDiagram) :
    hallInner ℚ (schurFun ℚ mu * schurFun ℚ nu) (schurFun ℚ lam) =
      hallInner ℚ (schurFun ℚ mu) (skewSchurFun ℚ lam nu) :=
  sorry

/-- **Theorem 7.15.6** (p. 338). For all shapes `λ`, `ν`, `ω s_{λ/ν} = s_{λ'/ν'}`. Stated over
any commutative ring (the book works over `ℚ`). -/
theorem omegaInvolution_skewSchurFun (lam nu : YoungDiagram) :
    omegaInvolution R (skewSchurFun R lam nu) = skewSchurFun R lam.transpose nu.transpose :=
  sorry

end

section

/-- **Corollary 7.16.3**, (7.71): for `μ ⊆ λ`, `N = |λ/μ|` and `ℓ(λ) ≤ n`,
`f^{λ/μ} = N! det(1/(λ_i - μ_j - i + j)!)_{i,j=1}^n`, where `1/k! = 0` for `k < 0` (p. 344; the
Lean indices `i, j` are the book's shifted by one, and `λ_{i+1} = lam.rowLen i`). -/
theorem numSkewSYT_eq_factorial_mul_det {n : ℕ} {lam mu : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    (hmu : mu ≤ lam) :
    (numSkewSYT lam mu : ℚ) = ((lam.cells \ mu.cells).card.factorial : ℚ) *
      (Matrix.of fun i j : Fin n =>
        invFactInt ((lam.rowLen i : ℤ) - mu.rowLen j - i + j)).det :=
  sorry

end

section

open Relation

/-- Given positive integers `a₁, …, a_k` (the list `a`) and a first row `i₀`, there is a border
strip `λ/μ` with `λ_i - μ_i = a_{i - i₀}` squares in row `i` for `i₀ ≤ i < i₀ + k` and no square
in any other row (p. 345; the book takes `i₀` to be its first row). -/
theorem exists_isBorderStrip_rowLen (a : List ℕ) (ha : ∀ x ∈ a, 0 < x) (i₀ : ℕ) :
    ∃ lam μ : YoungDiagram, IsBorderStrip lam μ ∧
      ∀ i, lam.rowLen i - μ.rowLen i = if i₀ ≤ i then a.getD (i - i₀) 0 else 0 :=
  sorry

end

section

open Finset

/-- **Proposition 7.18.2** (multiplicativity). For `f ∈ CF^m` and `g ∈ CFⁿ`,
`ch (f ∘ g) = (ch f) (ch g)`, `f ∘ g` the induction product. -/
theorem charMap_inductionProduct {m n : ℕ} {f : Equiv.Perm (Fin m) → ℚ}
    {g : Equiv.Perm (Fin n) → ℚ} (hf : f ∈ classFunctions (Equiv.Perm (Fin m)))
    (hg : g ∈ classFunctions (Equiv.Perm (Fin n))) :
    charMap (m + n) (inductionProduct f g) = charMap m f * charMap n g :=
  sorry

/-- **Corollary 7.18.3.** For a composition `α` of `n`, the characteristic map sends the
character `η^α` of `1_{𝔖_α}^{𝔖ₙ}` to `h_α = h_{α_1} ⋯ h_{α_ℓ}`. -/
theorem charMap_eta {n : ℕ} (α : Composition n) :
    charMap n (eta α) = (α.blocks.map (hsymmFun ℚ)).prod :=
  sorry

end

section

open Finset

/-- **Proposition 7.18.1.** The characteristic map is an isometry: for class functions `f, g` on
`𝔖ₙ`, `⟨f, g⟩_{CFⁿ} = ⟨ch f, ch g⟩_{Λⁿ}`. -/
theorem cfInner_eq_hallInner_charMap {n : ℕ} {f g : Equiv.Perm (Fin n) → ℚ}
    (hf : f ∈ classFunctions (Equiv.Perm (Fin n)))
    (hg : g ∈ classFunctions (Equiv.Perm (Fin n))) :
    cfInner f g = hallInner ℚ (charMap n f) (charMap n g) :=
  sorry

/-- **Proposition 7.18.2** (bijectivity). The characteristic map is a bijection from the class
functions `CFⁿ` on `𝔖ₙ` onto the degree-`n` symmetric functions `Λⁿ_ℚ`. -/
theorem bijOn_charMap (n : ℕ) :
    Set.BijOn (charMap n) (classFunctions (Equiv.Perm (Fin n)))
      (symmetricFunctionsDeg ℚ n) :=
  sorry

end

section

open CategoryTheory

/-- Theorem 7.18.5, first part (p. 354): for `λ ⊢ n`, `χ^λ` is an irreducible character of
`𝔖ₙ`, the character of a simple finite-dimensional complex representation. -/
theorem exists_simple_character_eq_chi {n : ℕ} (lam : n.Partition) :
    ∃ V : FDRep ℂ (Equiv.Perm (Fin n)), Simple V ∧ ∀ w, V.character w = (chi lam w : ℂ) :=
  sorry

/-- Theorem 7.18.5, second part (p. 354): every irreducible character of `𝔖ₙ` is some `χ^λ`,
`λ ⊢ n`. -/
theorem exists_chi_eq_character {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n))) [Simple V] :
    ∃ lam : n.Partition, ∀ w, V.character w = (chi lam w : ℂ) :=
  sorry

/-- Theorem 7.18.5, third part (p. 354): distinct partitions `λ ⊢ n` give distinct characters
`χ^λ`. -/
theorem chi_injective (n : ℕ) : Function.Injective (chi (n := n)) :=
  sorry

/-- Proposition 7.18.4 (p. 354): the image of the virtual characters `Rⁿ` of `𝔖ₙ` under the
characteristic map is `Λⁿ_ℤ`, the symmetric functions of degree `n` with integer coefficients. -/
theorem image_charMap_virtualCharacters (n : ℕ) :
    charMap n '' virtualCharacters n =
      MvPowerSeries.map (Int.castRingHom ℚ) '' (symmetricFunctionsDeg ℤ n : Set _) :=
  sorry

/-- Proposition 7.18.4, "Hence" (p. 354): the virtual characters are closed under the induction
product, `f ∈ R^m`, `g ∈ Rⁿ ⇒ f ∘ g ∈ R^{m+n}`; with Propositions 7.18.2 and 7.18.4 this makes
`ch : R → Λ_ℤ` a ring isomorphism. -/
theorem inductionProduct_mem_virtualCharacters {m n : ℕ} {f : Equiv.Perm (Fin m) → ℚ}
    {g : Equiv.Perm (Fin n) → ℚ} (hf : f ∈ virtualCharacters m) (hg : g ∈ virtualCharacters n) :
    inductionProduct f g ∈ virtualCharacters (m + n) :=
  sorry

end

section

open CategoryTheory Finset
universe u v

/-- A virtual character of `𝔖ₙ` is a class function (p. 353: `Rⁿ ⊆ CFⁿ`). -/
theorem mem_classFunctions_of_mem_virtualCharacters {n : ℕ} {f : Equiv.Perm (Fin n) → ℚ}
    (hf : f ∈ virtualCharacters n) : f ∈ classFunctions (Equiv.Perm (Fin n)) :=
  sorry

/-- An integer combination of virtual characters of `𝔖ₙ` is a virtual character (p. 353: `Rⁿ`
is a lattice in `CFⁿ`). -/
theorem sum_zsmul_mem_virtualCharacters {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (f : ι → Equiv.Perm (Fin n) → ℚ) (hf : ∀ i ∈ s, f i ∈ virtualCharacters n) :
    ∑ i ∈ s, c i • f i ∈ virtualCharacters n :=
  sorry

/-- `f^λ > 0`: every shape has a standard Young tableau (p. 354). -/
theorem numSYT_pos (lam : YoungDiagram) : 0 < numSYT lam :=
  sorry

end

section

open MvPowerSeries Finset
variable (R : Type*) [CommRing R]

open Classical in
/-- **Theorem 7.17.1**, (7.72) (p. 345): for `μ ⊢ m` and `r ∈ ℕ`,
`s_μ p_r = ∑_λ (-1)^{ht(λ/μ)} s_λ`, summed over the partitions `λ ⊇ μ` for which `λ/μ` is a
border strip of size `r` (these are exactly the `λ ⊢ m + r` with `λ/μ` a border strip). The case
`r = 0` holds with `p_0 = 1` and the empty border strip of height `0`. -/
theorem schurFun_mul_psumFun {m : ℕ} (μ : m.Partition) (r : ℕ) :
    schurFun R (youngDiagramOf μ) * psumFun R r =
      ∑ lam : (m + r).Partition,
        (if IsBorderStrip (youngDiagramOf lam) (youngDiagramOf μ) then
          (-1 : R) ^ cellsHeight ((youngDiagramOf lam).cells \ (youngDiagramOf μ).cells)
        else 0) • schurFun R (youngDiagramOf lam) :=
  sorry

end

section

/-- Proposition 7.17.6(a): for partitions `μ, ν ⊢ n`,
`∑_{λ ⊢ n} χ^λ(μ) χ^λ(ν) = z_μ δ_{μν}`. -/
theorem sum_charValue_mul_charValue {n : ℕ} (μ ν : n.Partition) :
    ∑ lam : n.Partition, charValue lam μ * charValue lam ν = if μ = ν then (zee μ : ℤ) else 0 :=
  sorry

/-- Proposition 7.17.6(b): for partitions `λ, μ ⊢ n`,
`∑_{ν ⊢ n} z_ν⁻¹ χ^λ(ν) χ^μ(ν) = δ_{λμ}`. -/
theorem sum_zee_inv_mul_charValue_mul_charValue {n : ℕ} (lam μ : n.Partition) :
    ∑ ν : n.Partition, (zee ν : ℚ)⁻¹ * (charValue lam ν : ℚ) * (charValue μ ν : ℚ) =
      if lam = μ then 1 else 0 :=
  sorry

end

section

open Finset

/-- (7.79): for `λ ⊢ n`, `deg χ^λ = χ^λ(1ⁿ) = f^λ`, the number of standard Young tableaux of
shape `λ`. -/
theorem borderStripChar_replicate_one {n : ℕ} (lam : n.Partition) :
    borderStripChar (youngDiagramOf lam) ⊥ (List.replicate n 1) =
      (numSYT (youngDiagramOf lam) : ℤ) :=
  sorry

end

section

open Finset

/-- `χ^{λ/μ}(α)` does not depend on the order of the entries of `α` (p. 348): if `β` is a
rearrangement of `α`, then `χ^{λ/μ}(α) = χ^{λ/μ}(β)`. -/
theorem borderStripChar_perm (lam μ : YoungDiagram) {α β : List ℕ} (h : α.Perm β) :
    borderStripChar lam μ α = borderStripChar lam μ β :=
  sorry

/-- Proposition 7.17.7: for the staircase `δ = (m - 1, m - 2, …, 1)`, the Schur function `s_δ`
is a polynomial in the odd power sums `p₁, p₃, p₅, …`. -/
theorem schurFun_staircaseShape_mem_adjoin (m : ℕ) :
    schurFun ℚ (staircaseShape m) ∈
      Algebra.adjoin ℚ (Set.range fun i : ℕ => psumFun ℚ (2 * i + 1)) :=
  sorry

end

section

open MvPowerSeries Finset
variable {R : Type*} [CommRing R]

/-- Theorem 7.17.3, (7.74): `s_μ p_α = ∑_λ χ^{λ/μ}(α) s_λ` for every finite sequence `α` of
natural numbers (a weak composition; `p_0 = 1`), the sum over the partitions `λ` of
`|μ| + α_1 + α_2 + ⋯`, with `χ^{λ/μ}(α)` given by (7.75). -/
theorem schurFun_mul_prod_psumFun {m : ℕ} (μ : m.Partition) (α : List ℕ) :
    schurFun R (youngDiagramOf μ) * (α.map (psumFun R)).prod =
      ∑ lam : (m + α.sum).Partition,
        (borderStripChar (youngDiagramOf lam) (youngDiagramOf μ) α : R) •
          schurFun R (youngDiagramOf lam) :=
  sorry

/-- Corollary 7.17.4, (7.76): `p_α = ∑_{λ ⊢ |α|} χ^λ(α) s_λ`, with `χ^λ(α) = χ^{λ/∅}(α)` given
by (7.75). -/
theorem prod_psumFun_eq_sum_borderStripChar (α : List ℕ) :
    (α.map (psumFun R)).prod =
      ∑ lam : α.sum.Partition,
        (borderStripChar (youngDiagramOf lam) ⊥ α : R) • schurFun R (youngDiagramOf lam) :=
  sorry

/-- Corollary 7.17.5, (7.78), the Murnaghan-Nakayama rule: if `|λ| = |μ| + N`, then
`s_{λ/μ} = ∑_{ν ⊢ N} z_ν⁻¹ χ^{λ/μ}(ν) p_ν`. (The book takes `μ ⊆ λ`; for `μ ⊄ λ` both sides
are `0`.) -/
theorem skewSchurFun_eq_sum_psumPartFun (lam μ : YoungDiagram) {N : ℕ}
    (hN : lam.cells.card = μ.cells.card + N) :
    skewSchurFun ℚ lam μ =
      ∑ ν : N.Partition,
        ((zee ν : ℚ)⁻¹ * borderStripChar lam μ (ν.parts.sort (· ≥ ·))) • psumPartFun ℚ ν :=
  sorry

end

section

open CategoryTheory MonoidalCategory MvPowerSeries

/-- Corollary 7.18.6 (p. 355): for `μ ⊢ m`, `ν ⊢ n` and `λ ⊢ m + n`, the Littlewood-Richardson
coefficient `c^λ_{μν} = ⟨s_λ, s_μ s_ν⟩` of (7.64) is nonnegative. -/
theorem lrCoeff_nonneg {m n : ℕ} (μ : m.Partition) (ν : n.Partition) (lam : (m + n).Partition) :
    0 ≤ lrCoeff (youngDiagramOf lam) (youngDiagramOf μ) (youngDiagramOf ν) :=
  sorry

/-- Young's rule, Proposition 7.18.7 (p. 355): for a composition `α` of `n` and `λ ⊢ n`, the
multiplicity `⟨η^α, χ^λ⟩` of the irreducible character `χ^λ` in `η^α` is the Kostka number
`K_{λα}`. -/
theorem cfInner_eta_chi {n : ℕ} (α : Composition n) (lam : n.Partition) :
    cfInner (eta α) (fun w => (chi lam w : ℚ)) =
      kostka (youngDiagramOf lam) α.blocks.toFinsupp :=
  sorry

end

section

open MvPowerSeries Finset
noncomputable section
section ReverseCompatible
variable (R : Type*) [CommRing R] {n : ℕ}

/-- **Lemma 7.19.3.** Let `π ∈ 𝔖_n` and let `S^r_π` be the set of reverse `π`-compatible
functions `f : [n] → ℙ`. Then `∑_{f ∈ S^r_π} x^f = L_{co(π)}(x)` (p. 358; the book prints
`f : [n] → ℕ`, read `ℙ`, which is the `ℕ` of this file shifted by one). -/
theorem funSetGF_reverseCompatSet (π : Equiv.Perm (Fin n)) :
    funSetGF R (reverseCompatSet π) = fundamentalQSym R (descentComp π) :=
  sorry

end ReverseCompatible
end
end

section

open MvPowerSeries Finset
noncomputable section
section ReversePOmega
variable (R : Type*) [CommRing R] {α : Type*} [PartialOrder α] [Fintype α]
  [DecidableLE α] {p : ℕ}

/-- **Theorem 7.19.4** (the fundamental theorem of reverse `(P, ω)`-partitions). Let
`𝒜^r(P, ω)` be the set of reverse `(P, ω)`-partitions. Then
`𝒜^r(P, ω) = ⊔_{π ∈ 𝓛(P, ω)} S^r_π` (disjoint union), identifying `σ : P → ℙ` with
`σ ∘ ω⁻¹ : [n] → ℙ` (p. 360): `σ` is a reverse `(P, ω)`-partition if and only if
`σ ∘ ω⁻¹ ∈ S^r_π` for exactly one `π ∈ 𝓛(P, ω)`. -/
theorem isReversePOmegaPartition_iff_existsUnique_mem_reverseCompatSet (ω : α ≃ Fin p)
    (σ : α → ℕ) :
    IsReversePOmegaPartition ω σ ↔
      ∃! π, π ∈ jordanHolderSet ω ∧ σ ∘ ω.symm ∈ reverseCompatSet π :=
  sorry

/-- **Corollary 7.19.5**, (7.95). `K_{P,ω} = ∑_{π ∈ 𝓛(P,ω)} L_{co(π)}`, the expansion of
`K_{P,ω}` in terms of the fundamental quasisymmetric functions (p. 360). -/
theorem reversePOmegaGF_eq_sum_fundamentalQSym (ω : α ≃ Fin p) :
    reversePOmegaGF R ω = ∑ π ∈ jordanHolderSet ω, fundamentalQSym R (descentComp π) :=
  sorry

end ReversePOmega
end
end

section

open MvPowerSeries Finset
noncomputable section
section SkewSchur
variable (R : Type*) [CommRing R] {lam mu : YoungDiagram}

/-- A reverse `(P_{λ/μ}, ω_{λ/μ})`-partition is just an SSYT of shape `λ/μ`, so
`K_{P_{λ/μ}, ω_{λ/μ}} = s_{λ/μ}` (p. 361: "It is immediate from the definition of
`K_{P,ω}`"). -/
theorem reversePOmegaGF_schurLabeling (h : mu ≤ lam) :
    reversePOmegaGF R (schurLabeling lam mu) = skewSchurFun R lam mu :=
  sorry

/-- **Lemma 7.19.6.** Let `w : P_{λ/μ} → [n]` be a linear extension. Then `D(T_w) = D(π_w)`
(p. 361). Here `T_w = T` is the standard tableau with the entries of `w`, and
`π_w = ω_{λ/μ} ∘ w⁻¹` in one-line notation. -/
theorem descentSet_schurLabeling_eq_skewSytDescentSet (T : SkewStandardYoungTableau lam mu)
    (w : SkewCells lam mu ≃ Fin (Fintype.card (SkewCells lam mu)))
    (hw : ∀ c, (w c : ℕ) = T.1 c.1.1 c.1.2) :
    descentSet ⇑(w.symm.trans (schurLabeling lam mu)) = skewSytDescentSet T :=
  sorry

/-- **Theorem 7.19.7.** `s_{λ/μ} = ∑_T L_{co(T)}`, where `T` ranges over all SYTs of shape
`λ/μ` (p. 361). -/
theorem skewSchurFun_eq_sum_fundamentalQSym (h : mu ≤ lam) :
    skewSchurFun R lam mu = ∑ T : SkewStandardYoungTableau lam mu,
      fundamentalQSym R (compOfSet (lam.cells \ mu.cells).card (skewSytDescentSet T)) :=
  sorry

/-- There is a standard tableau of every skew shape `λ/μ`, `μ ⊆ λ`: a witness that the sums
over the standard tableaux of shape `λ/μ` in this section are not over an empty type. -/
theorem SkewStandardYoungTableau.nonempty_of_le (h : mu ≤ lam) :
    Nonempty (SkewStandardYoungTableau lam mu) :=
  sorry

end SkewSchur
end
end

section

open MvPowerSeries Finset
variable (R : Type*) [CommRing R]

/-- "Clearly every symmetric function is quasisymmetric" (p. 356): `Λⁿ ⊆ 𝒬ⁿ`. -/
theorem symmetricFunctionsDeg_le_qsymDeg (n : ℕ) :
    symmetricFunctionsDeg R n ≤ qsymDeg R n :=
  sorry

/-- "It is clear that `co(S_α) = α`" (p. 356): for `α ∈ Comp(n)`, `co(S_α) = α`. -/
theorem compOfSet_partialSumSet {n : ℕ} (α : Composition n) :
    compOfSet n (partialSumSet α) = α :=
  sorry

/-- "`S_{co(S)} = S`" (p. 356): for `S ⊆ [n-1]`, `S_{co(S)} = S`. -/
theorem partialSumSet_compOfSet {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    partialSumSet (compOfSet n S) = S :=
  sorry

/-- Proposition 7.19.1, (7.90) (p. 357): for `α ∈ Comp(n)`,
`L_α = ∑_{S_α ⊆ T ⊆ [n-1]} M_{co(T)}`. -/
theorem fundamentalQSym_eq_sum_monomialQSym {n : ℕ} (α : Composition n) :
    fundamentalQSym R α =
      ∑ T ∈ (Icc 1 (n - 1)).powerset with partialSumSet α ⊆ T,
        monomialQSym R (compOfSet n T) :=
  sorry

/-- Proposition 7.19.1, (7.91) (p. 357): for `α ∈ Comp(n)`,
`M_α = ∑_{S_α ⊆ T ⊆ [n-1]} (-1)^{#(T - S_α)} L_{co(T)}`. -/
theorem monomialQSym_eq_sum_fundamentalQSym {n : ℕ} (α : Composition n) :
    monomialQSym R α =
      ∑ T ∈ (Icc 1 (n - 1)).powerset with partialSumSet α ⊆ T,
        (-1 : R) ^ (T \ partialSumSet α).card • fundamentalQSym R (compOfSet n T) :=
  sorry

/-- Proposition 7.19.1, last sentence (p. 357): "Hence the set `{L_α : α ∈ Comp(n)}` is a basis
for `𝒬ⁿ`." -/
theorem exists_basis_fundamentalQSym (n : ℕ) :
    ∃ b : Module.Basis (Composition n) R (qsymDeg R n),
      ∀ α, (b α : MvPowerSeries ℕ R) = fundamentalQSym R α :=
  sorry

/-- Proposition 7.19.2 (p. 357): let `f ∈ 𝒬ⁿ`, say `f = ∑_{α ∈ Comp(n)} c_α M_α`. Then
`f ∈ Λⁿ` if and only if for any two compositions `α` and `β` of `n` that have the same multiset
of parts, we have `c_α = c_β`. -/
theorem mem_symmetricFunctionsDeg_iff_monomialQSym_coeff {n : ℕ} {f : MvPowerSeries ℕ R}
    (hf : f ∈ qsymDeg R n) (c : Composition n → R) (hc : f = ∑ α, c α • monomialQSym R α) :
    f ∈ symmetricFunctionsDeg R n ↔
      ∀ α β : Composition n, (α.blocks : Multiset ℕ) = β.blocks → c α = c β :=
  sorry

end

section

open Finset
variable (R : Type*) [CommRing R] {lam mu : YoungDiagram}

/-- Proposition 7.19.9 (p. 362): let `|λ/μ| = N`. For `1 ≤ i ≤ N - 1`, the number `d_i(λ/μ)` of
standard Young tableaux `T` of shape `λ/μ` with `i ∈ D(T)` is independent of `i`. -/
theorem card_filter_mem_skewSytDescentSet_eq (h : mu ≤ lam) {i j : ℕ}
    (hi : i ∈ Icc 1 ((lam.cells \ mu.cells).card - 1))
    (hj : j ∈ Icc 1 ((lam.cells \ mu.cells).card - 1)) :
    #{T : SkewStandardYoungTableau lam mu | i ∈ skewSytDescentSet T} =
      #{T : SkewStandardYoungTableau lam mu | j ∈ skewSytDescentSet T} :=
  sorry

/-- Lemma 7.19.10 (p. 363): for `α ∈ Comp(n)`,
`L_α(1, q, q², …) = q^{e(α)} / ((1 - q)(1 - q²) ⋯ (1 - qⁿ))`, where `e(α) = ∑_{i ∈ S_α} (n - i)`;
the denominator is multiplied out. -/
theorem principalSpecialization_fundamentalQSym_mul_bracketFactorial {n : ℕ}
    (α : Composition n) :
    principalSpecialization R (fundamentalQSym R α) *
        bracketFactorial (PowerSeries.X : PowerSeries R) n =
      PowerSeries.X ^ (∑ i ∈ partialSumSet α, (n - i)) :=
  sorry

/-- Proposition 7.19.11 (p. 363): let `|λ/μ| = N`. Then
`s_{λ/μ}(1, q, q², …) = ∑_T q^{maj(T)} / ((1 - q)(1 - q²) ⋯ (1 - q^N))`, where `T` ranges over
all standard Young tableaux of shape `λ/μ`; the denominator is multiplied out. -/
theorem principalSpecialization_skewSchurFun_mul_bracketFactorial (h : mu ≤ lam) :
    principalSpecialization R (skewSchurFun R lam mu) *
        bracketFactorial (PowerSeries.X : PowerSeries R) (lam.cells \ mu.cells).card =
      ∑ T : SkewStandardYoungTableau lam mu, PowerSeries.X ^ sytMaj T :=
  sorry

/-- Proposition 7.19.12 (p. 364): let `|λ/μ| = N`. Then
`s_{λ/μ}(1, q, …, q^{m-1}) = ∑_T [m - d(T) + N - 1, N]_q q^{maj(T)}`, where `T` ranges over all
standard Young tableaux of shape `λ/μ` and `d(T) = #D(T)`. The bold binomial coefficient is the
`q`-binomial coefficient. In `ℕ` the top `m + N - 1 - d(T)` is the book's `m - d(T) + N - 1`
(`d(T) ≤ N - 1` for `N ≥ 1`; for `N = 0` both binomials are `1`). -/
theorem principalSpecializationFin_skewSchurFun (h : mu ≤ lam) (m : ℕ) :
    principalSpecializationFin R m (skewSchurFun R lam mu) =
      ∑ T : SkewStandardYoungTableau lam mu,
        qBinom R (m + (lam.cells \ mu.cells).card - 1 - sytDes T) (lam.cells \ mu.cells).card *
          Polynomial.X ^ sytMaj T :=
  sorry

end

section

open Finset
noncomputable section

/-- **MacMahon's box formula** (Theorem 7.21.7, (7.107), p. 377). For `r, c, t ∈ ℙ` with
`r ≤ c`, writing `[i] = 1 - q^i`, `∑_{π ⊆ B(r,c,t)} q^{|π|}` is the product over
`1 ≤ k ≤ c + r - 1` of `[t + k] / [k]` to the power `min(k, r, c + r - k)`, that is
`[t+1][t+2]²⋯[t+c+r-1] / ([1][2]²⋯[c+r-1])`. Here `π ⊆ B(r,c,t)` (p. 372; printed `π ∈ B(r,c,t)`)
is `π.diagram ⊆ box r c t`, and the index `k ∈ range (c + r - 1)` is the book's `k + 1`. -/
theorem sum_size_subset_box (r c t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) (hrc : r ≤ c) :
    PowerSeries.mk (fun k =>
        (Nat.card {π : PlanePartition // π.diagram ⊆ box r c t ∧ π.size = k} : ℚ)) =
      (∏ k ∈ range (c + r - 1),
          (1 - PowerSeries.X ^ (t + k + 1)) ^ min (k + 1) (min r (c + r - (k + 1)))) *
        (∏ k ∈ range (c + r - 1),
          (1 - PowerSeries.X ^ (k + 1)) ^ min (k + 1) (min r (c + r - (k + 1))))⁻¹ :=
  sorry

end
end

section

open Finset
noncomputable section

/-- **Lemma 7.21.1, (7.101)** (p. 373). For `λ` with `ℓ(λ) ≤ n` and `μ_i = λ_i + n - i`, with
`[k] = 1 - q^k` and `[k]! = [1][2]⋯[k]`,
`∏_{u ∈ λ} [h(u)] = ∏_{i=1}^{n} [μ_i]! / ∏_{1 ≤ i < j ≤ n} [μ_i - μ_j]` in `ℚ[[q]]` (the book's
`∏_{i ≥ 1}` is a misprint for `∏_{i=1}^{n}`). Indices are `0`-based: `μ.rowLen i + n - (i + 1)`
is the book's `μ_{i+1}`, and `j ∈ Ioo i n` runs over its `i + 1 < j + 1 ≤ n`. -/
theorem prod_one_sub_X_pow_hookLength (μ : YoungDiagram) (n : ℕ) (hn : μ.colLen 0 ≤ n) :
    ∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u : PowerSeries ℚ) =
      (∏ i ∈ range n, bracketFactorial (PowerSeries.X : PowerSeries ℚ)
          (μ.rowLen i + n - (i + 1))) *
        (∏ i ∈ range n, ∏ j ∈ Ioo i n, (1 - PowerSeries.X ^
          (μ.rowLen i + n - (i + 1) - (μ.rowLen j + n - (j + 1))) : PowerSeries ℚ))⁻¹ :=
  sorry

/-- **Lemma 7.21.1, (7.102)** (p. 373). For `λ` with `ℓ(λ) ≤ n` and `μ_i = λ_i + n - i`, with
`[k] = 1 - q^k` and `[k]! = [1][2]⋯[k]`,
`∏_{u ∈ λ} [n + c(u)] = ∏_{i=1}^{n} [μ_i]! / [n - i]!` in `ℚ[[q]]`. Indices are `0`-based: a cell
`u` is the book's `(u.1 + 1, u.2 + 1)`, so `n + c(u) = n + u.2 - u.1` (exact, as
`u.1 < ℓ(λ) ≤ n`), and `μ.rowLen i + n - (i + 1)` is the book's `μ_{i+1}`. -/
theorem prod_one_sub_X_pow_add_cellContent (μ : YoungDiagram) (n : ℕ) (hn : μ.colLen 0 ≤ n) :
    ∏ u ∈ μ.cells, (1 - PowerSeries.X ^ (n + u.2 - u.1) : PowerSeries ℚ) =
      ∏ i ∈ range n, bracketFactorial (PowerSeries.X : PowerSeries ℚ)
          (μ.rowLen i + n - (i + 1)) *
        (bracketFactorial (PowerSeries.X : PowerSeries ℚ) (n - (i + 1)))⁻¹ :=
  sorry

/-- **Theorem 7.21.2** (the hook-content formula, p. 374). For `λ ∈ Par` and `n ∈ ℙ`,
`s_λ(1, q, …, q^{n-1}) = q^{b(λ)} ∏_{u ∈ λ} [n + c(u)] / [h(u)]`, with `[k] = 1 - q^k`, in the
field `ℚ((q))` of Laurent series (for `n < ℓ(λ)` the cell `(n + 1, 1)` gives `[0] = 0` and both
sides vanish). Cells are `0`-based (`hookLength`, `cellContent`, `rowIndexSum`). -/
theorem principalSpecializationFin_schurFun_eq_prod_hook_content (μ : YoungDiagram) (n : ℕ)
    (hn : 1 ≤ n) :
    HahnSeries.ofPowerSeries ℤ ℚ
        ((principalSpecializationFin ℚ n (schurFun ℚ μ) : Polynomial ℚ) : PowerSeries ℚ) =
      (HahnSeries.single (rowIndexSum μ : ℤ) (1 : ℚ) : LaurentSeries ℚ) *
        ∏ u ∈ μ.cells, (1 - HahnSeries.single ((n : ℤ) + cellContent u) (1 : ℚ)) /
          (1 - HahnSeries.single (hookLength μ u : ℤ) (1 : ℚ)) :=
  sorry

/-- **Corollary 7.21.3** (p. 375). For `λ ∈ Par`, `s_λ(1, q, q², …) = q^{b(λ)} / ∏_{u ∈ λ} [h(u)]`,
with `[k] = 1 - q^k`, in `ℚ[[q]]` (the product has constant coefficient `1`, so it is a unit).
Cells are `0`-based (`hookLength`, `rowIndexSum`). -/
theorem principalSpecialization_schurFun (μ : YoungDiagram) :
    principalSpecialization ℚ (schurFun ℚ μ) =
      PowerSeries.X ^ rowIndexSum μ * (∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u))⁻¹ :=
  sorry

/-- Corollary 7.21.4, equation (7.106) (p. 376): for every partition `λ` and `n ∈ ℙ`,
`s_λ(1ⁿ) = ∏_{u ∈ λ} (n + c(u)) / h(u)`, with `c(u)` the content and `h(u)` the hook length
of the cell `u` (cells `0`-indexed; `c` and `h` are unchanged by the shift of both indices). -/
theorem evalOnes_schurFun_eq_prod_content_div_hookLength (μ : YoungDiagram) (n : ℕ)
    (hn : 1 ≤ n) :
    evalOnes ℚ n (schurFun ℚ μ) =
      ∏ u ∈ μ.cells, ((n : ℚ) + (cellContent u : ℚ)) / (hookLength μ u : ℚ) :=
  sorry

/-- Corollary 7.21.4, "in particular" (p. 376): `s_λ(1ⁿ)`, regarded as a polynomial in `n`, has
only integer zeros. Stated as: there is a polynomial `P ∈ ℚ[n]` with `P(n) = s_λ(1ⁿ)` for
every `n ∈ ℙ` (such a `P` is unique, being fixed at infinitely many points), and every complex
zero of `P` is an integer. -/
theorem exists_polynomial_evalOnes_schurFun_zeros_int (μ : YoungDiagram) :
    ∃ P : Polynomial ℚ,
      (∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = evalOnes ℚ n (schurFun ℚ μ)) ∧
      ∀ z : ℂ, Polynomial.aeval z P = 0 → ∃ k : ℤ, z = k :=
  sorry

/-- Corollary 7.21.5 (p. 376): for every partition `λ`, with `n = |λ|`,
`∑_T q^{maj(T)} = q^{b(λ)} [n]! / ∏_{u ∈ λ} [h(u)]`, `T` ranging over the standard Young
tableaux of shape `λ`, `maj(T) = ∑_{i ∈ D(T)} i` (p. 363) and `[k] = 1 - q^k`. The left side is
the series whose `k`-th coefficient is the number of `T` with `maj(T) = k`; `D(T)` is `1`-based
as in the book (`sytDescentSet`), although the tableau entries are `0, …, n - 1`. -/
theorem mk_card_maj_standardYoungTableau_eq (μ : YoungDiagram) :
    PowerSeries.mk (fun k => (Nat.card {T : StandardYoungTableau μ //
        ∑ i ∈ sytDescentSet T, i = k} : ℚ)) =
      PowerSeries.X ^ rowIndexSum μ * bracketFactorial PowerSeries.X μ.cells.card *
        (∏ u ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ u))⁻¹ :=
  sorry

/-- Corollary 7.21.6, the hook-length formula (p. 376): for `λ ⊢ n`,
`f^λ = n! / ∏_{u ∈ λ} h(u)`, `f^λ` the number of standard Young tableaux of shape `λ`. -/
theorem numSYT_eq_factorial_div_prod_hookLength (μ : YoungDiagram) :
    (numSYT μ : ℚ) =
      (μ.cells.card.factorial : ℚ) / ∏ u ∈ μ.cells, (hookLength μ u : ℚ) :=
  sorry

end
end

section

open Finset
noncomputable section

open MvPowerSeries MvPowerSeries.WithPiTopology in
/-- **Theorem 7.20.1** (p. 366). For `r, c ∈ ℙ`,
`∑_{π ∈ 𝒫(r, c)} q^{tr(π)} x^{|π|} = ∏_{i=1}^{r} ∏_{j=1}^{c} (1 - q x^{i+j-1})⁻¹`,
in `ℚ[[q, x]]` with `q = X 0` and `x = X 1`, the sum converging in the coefficientwise (Pi)
topology. The product indices are `0`-based: the book's factor `(i, j)` is the factor
`(i - 1, j - 1)` here, with exponent `(i - 1) + (j - 1) + 1 = i + j - 1`. -/
theorem hasSum_trace_size_planePartitionsRC (r c : ℕ) (hr : 1 ≤ r) (hc : 1 ≤ c) :
    HasSum (fun π : planePartitionsRC r c =>
        (X 0 ^ π.1.trace * X 1 ^ π.1.size : MvPowerSeries (Fin 2) ℚ))
      (∏ i ∈ range r, ∏ j ∈ range c, (1 - X 0 * X 1 ^ (i + j + 1))⁻¹) :=
  sorry

open PowerSeries PowerSeries.WithPiTopology in
/-- **Corollary 7.20.2**, (7.100) (p. 369). For `r ∈ ℙ`,
`∑_{π ∈ 𝒫(r)} x^{|π|} = ∏_{i ≥ 1} (1 - x^i)^{-min(i, r)}`, in `ℚ[[x]]` with the coefficientwise
(Pi) topology; `𝒫(r)` is the set of plane partitions with at most `r` rows. The product index is
`0`-based: the factor `i` here is the book's factor `i + 1`. -/
theorem hasSum_size_planePartitionsR (r : ℕ) (hr : 1 ≤ r) :
    HasSum (fun π : planePartitionsR r => (X ^ π.1.size : PowerSeries ℚ))
      (∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ min (i + 1) r) :=
  sorry

open PowerSeries PowerSeries.WithPiTopology in
/-- **Corollary 7.20.3** (MacMahon, p. 369). `∑_{π} x^{|π|} = ∏_{i ≥ 1} (1 - x^i)^{-i}`, the sum
over all plane partitions, in `ℚ[[x]]` with the coefficientwise (Pi) topology. The product index
is `0`-based: the factor `i` here is the book's factor `i + 1`. -/
theorem hasSum_size_planePartition :
    HasSum (fun π : PlanePartition => (X ^ π.size : PowerSeries ℚ))
      (∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ (i + 1)) :=
  sorry

open MvPowerSeries MvPowerSeries.WithPiTopology in
/-- **Theorem 7.20.4** (p. 370). For `r ∈ ℙ`, with `𝒮(r)` the symmetric plane partitions with
at most `r` rows, `∑_{σ ∈ 𝒮(r)} q^{tr(σ)} x^{|σ|}` equals
`∏_{i=1}^r (1 - q x^{2i-1})^{-1} ∏_{1 ≤ i < j ≤ r} (1 - q² x^{2(i+j-1)})^{-1}` in `ℚ[[q, x]]`
(`q = X 0`, `x = X 1`, coefficientwise topology). Indices are `0`-based: for `i, j < r`, the
book's `2i - 1` is `2 * i + 1` and its `2(i + j - 1)` is `2 * (i + j + 1)`. -/
theorem hasSum_trace_size_symmPlanePartitionsR (r : ℕ) (hr : 1 ≤ r) :
    HasSum (fun σ : symmPlanePartitionsR r =>
        (X 0 ^ σ.1.trace * X 1 ^ σ.1.size : MvPowerSeries (Fin 2) ℚ))
      ((∏ i ∈ range r, (1 - X 0 * X 1 ^ (2 * i + 1) : MvPowerSeries (Fin 2) ℚ)⁻¹) *
        ∏ j ∈ range r, ∏ i ∈ range j,
          (1 - X 0 ^ 2 * X 1 ^ (2 * (i + j + 1)) : MvPowerSeries (Fin 2) ℚ)⁻¹) :=
  sorry

open PowerSeries PowerSeries.WithPiTopology in
/-- **Corollary 7.20.5** (p. 371). With `𝒮` the set of all symmetric plane partitions,
`∑_{σ ∈ 𝒮} x^{|σ|} = ∏_{i ≥ 1} 1 / ((1 - x^{2i-1}) (1 - x^{2i})^{⌊i/2⌋})`,
as a sum in `ℚ[[x]]` for the coefficientwise topology (as in Corollaries 7.20.2 and 7.20.3).
Indices are `0`-based: the book's factor `i ≥ 1` is `i + 1` with `i : ℕ`, so `2i - 1`, `2i` and
`⌊i/2⌋` become `2 * i + 1`, `2 * i + 2` and `(i + 1) / 2`. -/
theorem hasSum_size_isSymmetric_planePartition :
    HasSum (fun σ : {σ : PlanePartition // σ.IsSymmetric} => (X ^ σ.1.size : PowerSeries ℚ))
      (∏' i : ℕ, ((1 - X ^ (2 * i + 1) : PowerSeries ℚ)⁻¹ *
        (1 - X ^ (2 * i + 2) : PowerSeries ℚ)⁻¹ ^ ((i + 1) / 2))) :=
  sorry

end
end

section

open Finset MvPowerSeries
noncomputable section

/-- Corollary 7.23.6 (p. 384): every `f ∈ Λⁿ` satisfies
`f = ∑_{α ∈ Comp(n)} ⟨f, s_{B_α}⟩ L_α`. -/
theorem eq_sum_hallInner_borderStrip_smul_fundamentalQSym {n : ℕ} (f : MvPowerSeries ℕ ℚ)
    (hf : f ∈ symmetricFunctionsDeg ℚ n) :
    f = ∑ α : Composition n,
      hallInner ℚ f (skewSchurFun ℚ (borderStrip α).1 (borderStrip α).2) •
        fundamentalQSym ℚ α :=
  sorry

/-- Corollary 7.23.7 (p. 385): `∑_{λ ⊢ n} s_λ(x) s_λ(y) =
∑_{α, β ∈ Comp(n)} ⟨s_{B_α}, s_{B_β}⟩ L_α(x) L_β(y)`. -/
theorem sum_schurFun_mul_schurFun_eq_sum_hallInner_borderStrip (n : ℕ) :
    ∑ μ : n.Partition, xVars ℚ (schurFun ℚ (youngDiagramOf μ)) *
        yVars ℚ (schurFun ℚ (youngDiagramOf μ)) =
      ∑ α : Composition n, ∑ β : Composition n,
        hallInner ℚ (skewSchurFun ℚ (borderStrip α).1 (borderStrip α).2)
            (skewSchurFun ℚ (borderStrip β).1 (borderStrip β).2) •
          (xVars ℚ (fundamentalQSym ℚ α) * yVars ℚ (fundamentalQSym ℚ β)) :=
  sorry

/-- Corollary 7.23.8 (p. 385), indexed by compositions: for `α, β ∈ Comp(n)`, the number of
`w ∈ 𝔖_n` with `D(w⁻¹) = S_α` and `D(w) = S_β` is `⟨s_{B_α}, s_{B_β}⟩`. -/
theorem card_invDescentSet_descentSet_eq_hallInner {n : ℕ} (α β : Composition n) :
    ((univ.filter fun w : Equiv.Perm (Fin n) =>
        invDescentSet w = partialSumSet α ∧ descentSet ⇑w = partialSumSet β).card : ℚ) =
      hallInner ℚ (skewSchurFun ℚ (borderStrip α).1 (borderStrip α).2)
        (skewSchurFun ℚ (borderStrip β).1 (borderStrip β).2) :=
  sorry

end
end

section

open Finset

/-- `B_α` is a border strip (p. 383): for a composition `α` of `n`, the skew shape
`borderStrip α = (λ, μ)` has `μ ⊆ λ`, and `λ/μ` is connected with no `2 × 2` square. -/
theorem isBorderStrip_borderStrip {n : ℕ} (α : Composition n) :
    IsBorderStrip (borderStrip α).1 (borderStrip α).2 :=
  sorry

/-- `B_α` has `α_i` squares in row `ℓ - i + 1` (p. 383): with `0`-indexed rows from the top,
row `r` of `λ/μ` has `α_{ℓ - r}` cells for `r < ℓ` (the `r`-th entry of the reversed
composition) and no cell for `r ≥ ℓ`. -/
theorem card_row_borderStrip {n : ℕ} (α : Composition n) (r : ℕ) :
    #{c ∈ (borderStrip α).1.cells \ (borderStrip α).2.cells | c.1 = r} =
      α.blocks.reverse.getD r 0 :=
  sorry

/-- `B_α` has `n` squares (p. 383): `|λ/μ| = α_1 + ⋯ + α_ℓ = n`. -/
theorem card_borderStrip_cells {n : ℕ} (α : Composition n) :
    #((borderStrip α).1.cells \ (borderStrip α).2.cells) = n :=
  sorry

/-- **Lemma 7.23.3** (p. 383). For a composition `α` of `n` and the Schur labeling `ω` of
`P_{B_α}` (transported to the labels `Fin n`), the Jordan–Hölder set `L(P_{B_α}, ω_{B_α})`
consists of the permutations `w ∈ 𝔖_n` with `co(w⁻¹) = α`. -/
theorem jordanHolderSet_borderStrip {n : ℕ} (α : Composition n) :
    jordanHolderSet ((schurLabeling (borderStrip α).1 (borderStrip α).2).trans
        (finCongr ((Fintype.card_coe _).trans (card_borderStrip_cells α)))) =
      univ.filter fun w => descentComp w⁻¹ = α :=
  sorry

/-- **Corollary 7.23.4** (p. 384). For a composition `α` of `n`,
`s_{B_α} = ∑_{w ∈ 𝔖_n, co(w⁻¹) = α} L_{co(w)}`. -/
theorem skewSchurFun_borderStrip (R : Type*) [CommRing R] {n : ℕ} (α : Composition n) :
    skewSchurFun R (borderStrip α).1 (borderStrip α).2 =
      ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => descentComp w⁻¹ = α),
        fundamentalQSym R (descentComp w) :=
  sorry

/-- **Corollary 7.23.5**, (7.116) (p. 384). For `n ∈ ℕ`,
`∑_{λ ⊢ n} s_λ(x) s_λ(y) = ∑_{α ∈ Comp(n)} L_α(x) s_{B_α}(y)`. -/
theorem sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym_mul_skewSchurFun_borderStrip
    (R : Type*) [CommRing R] (n : ℕ) :
    ∑ μ : n.Partition, xVars R (schurFun R (youngDiagramOf μ)) *
        yVars R (schurFun R (youngDiagramOf μ)) =
      ∑ α : Composition n, xVars R (fundamentalQSym R α) *
        yVars R (skewSchurFun R (borderStrip α).1 (borderStrip α).2) :=
  sorry

end

section

open MvPowerSeries Finset
variable {n : ℕ}

/-- Theorem 7.23.17 (p. 389): for `w ∈ 𝔖_n` with `sh(w) = λ` and every `i ≥ 1`,
`λ'_1 + ⋯ + λ'_i` is the length of the longest subsequence of `w` that is a union of `i`
decreasing subsequences. -/
theorem sum_colLen_rskShape_eq_maxDecUnionLength (w : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : 1 ≤ i) :
    ∑ r ∈ range i, (rskShape w).colLen r = maxDecUnionLength (⇑w) i :=
  sorry

/-- Theorem 7.23.17, "in particular" (p. 389): for `w ∈ 𝔖_n` with `sh(w) = λ`, `λ'_1` is the
length `ds(w)` of the longest decreasing subsequence of `w`. -/
theorem colLen_zero_rskShape_eq_ldsLength (w : Equiv.Perm (Fin n)) :
    (rskShape w).colLen 0 = ldsLength (⇑w) :=
  sorry

/-- Corollary 7.23.18 (p. 389): the number `g_{p,q}(n)` of `w ∈ 𝔖_n` with `is(w) = p` and
`ds(w) = q` is `∑ (f^λ)²` over the partitions `λ ⊢ n` with `λ_1 = p` and `λ'_1 = q`. -/
theorem card_lisLength_ldsLength_eq_sum_numSYT_sq (p q : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => lisLength (⇑w) = p ∧ ldsLength (⇑w) = q).card =
      ∑ μ ∈ univ.filter (fun μ : n.Partition =>
          partitionPart μ 0 = p ∧ partitionPart (partitionConjugate μ) 0 = q),
        numSYT (youngDiagramOf μ) ^ 2 :=
  sorry

/-- Proposition 7.23.20 (p. 390): for fixed `p`, `q`, `n`, with `g_{p,q,S,T}(n)` the number of
`w ∈ 𝔖_n` with `is(w) = p`, `ds(w) = q`, `D(w⁻¹) = S` and `D(w) = T`,
`∑_{S,T ⊆ [n-1]} g_{p,q,S,T}(n) L_{co(S)}(x) L_{co(T)}(y) = ∑ s_λ(x) s_λ(y)`, the sum over the
partitions `λ ⊢ n` with `λ_1 = p` and `λ'_1 = q`. -/
theorem sum_card_descentSet_fundamentalQSym_eq_sum_schurFun (R : Type*) [CommRing R]
    (p q : ℕ) :
    ∑ S ∈ (Icc 1 (n - 1)).powerset, ∑ T ∈ (Icc 1 (n - 1)).powerset,
        (((univ.filter fun w : Equiv.Perm (Fin n) => lisLength (⇑w) = p ∧
            ldsLength (⇑w) = q ∧ invDescentSet w = S ∧ descentSet (⇑w) = T).card : ℕ) :
          MvPowerSeries (ℕ ⊕ ℕ) R) *
          (xVars R (fundamentalQSym R (compOfSet n S)) *
            yVars R (fundamentalQSym R (compOfSet n T))) =
      ∑ μ ∈ univ.filter (fun μ : n.Partition =>
          partitionPart μ 0 = p ∧ partitionPart (partitionConjugate μ) 0 = q),
        xVars R (schurFun R (youngDiagramOf μ)) * yVars R (schurFun R (youngDiagramOf μ)) :=
  sorry

end

section

open Finset

/-- Lemma 7.23.1, second assertion (p. 382): if `w ∈ 𝔖_n` and `w →RSK (P, Q)`, then the
recording tableau has the descent set of `w`, `D(Q) = D(w)`. -/
theorem sytDescentSet_recording_eq_descentSet {n : ℕ} (w : Equiv.Perm (Fin n))
    {lam : YoungDiagram} (P Q : StandardYoungTableau lam)
    (h : rsk (permNatMatrix w) = (ssytRows P.1, ssytRows Q.1)) :
    sytDescentSet Q = descentSet ⇑w :=
  sorry

/-- Lemma 7.23.1, first assertion (p. 382): if `w ∈ 𝔖_n` and `w →RSK (P, Q)`, then the
insertion tableau has the descent set of `w⁻¹`, `D(P) = D(w⁻¹)`. -/
theorem sytDescentSet_insertion_eq_invDescentSet {n : ℕ} (w : Equiv.Perm (Fin n))
    {lam : YoungDiagram} (P Q : StandardYoungTableau lam)
    (h : rsk (permNatMatrix w) = (ssytRows P.1, ssytRows Q.1)) :
    sytDescentSet P = invDescentSet w :=
  sorry

/-- Theorem 7.23.2, (7.114) (p. 383): `∑_{λ ⊢ n} s_λ(x) s_λ(y) =
∑_{w ∈ 𝔖_n} L_{co(w⁻¹)}(x) L_{co(w)}(y)`. -/
theorem sum_schurFun_mul_schurFun_eq_sum_fundamentalQSym (R : Type*) [CommRing R] (n : ℕ) :
    ∑ μ : n.Partition, xVars R (schurFun R (youngDiagramOf μ)) *
        yVars R (schurFun R (youngDiagramOf μ)) =
      ∑ w : Equiv.Perm (Fin n), xVars R (fundamentalQSym R (descentComp w⁻¹)) *
        yVars R (fundamentalQSym R (descentComp w)) :=
  sorry

/-- Theorem 7.23.2, (7.115) (p. 383): `∑_{λ ⊢ n} s_λ(x) s_{λ'}(y) =
∑_{w ∈ 𝔖_n} L_{co(w⁻¹)}(x) L_{co'(w)}(y)`, where `co'(w) = co([n - 1] - D(w))`. -/
theorem sum_schurFun_mul_schurFun_conjugate_eq_sum_fundamentalQSym (R : Type*) [CommRing R]
    (n : ℕ) :
    ∑ μ : n.Partition, xVars R (schurFun R (youngDiagramOf μ)) *
        yVars R (schurFun R (youngDiagramOf (partitionConjugate μ))) =
      ∑ w : Equiv.Perm (Fin n), xVars R (fundamentalQSym R (descentComp w⁻¹)) *
        yVars R (fundamentalQSym R (compOfSet n (Icc 1 (n - 1) \ descentSet ⇑w))) :=
  sorry

end

section

open MvPowerSeries Finset

/-- Corollary 7.23.9, (7.117) (p. 385): `F_n(q, t) = ∑_{w ∈ 𝔖_n} q^{maj(w⁻¹)} t^{maj(w)}` equals
`∑_{λ ⊢ n} q^{b(λ)} t^{b(λ)} [n]!_q [n]!_t / ∏_{u ∈ λ} [h(u)]_q [h(u)]_t`, with `q = X 0`,
`t = X 1` and `[k]_q = 1 - q^k`. -/
theorem sum_X_pow_imaj_mul_X_pow_maj (n : ℕ) :
    (∑ w : Equiv.Perm (Fin n), X 0 ^ imaj w * X 1 ^ maj ⇑w : MvPowerSeries (Fin 3) ℚ) =
      ∑ μ : n.Partition,
        X 0 ^ rowIndexSum (youngDiagramOf μ) * X 1 ^ rowIndexSum (youngDiagramOf μ) *
          bracketFactorial (X 0) n * bracketFactorial (X 1) n *
          (∏ c ∈ (youngDiagramOf μ).cells,
            (1 - X 0 ^ hookLength (youngDiagramOf μ) c) *
              (1 - X 1 ^ hookLength (youngDiagramOf μ) c))⁻¹ :=
  sorry

open scoped MvPowerSeries.WithPiTopology in
/-- Corollary 7.23.9, the "double Eulerian" generating function (p. 385):
`∑_{n ≥ 0} F_n(q, t) zⁿ / ([n]!_q [n]!_t) = ∏_{i, j ≥ 0} 1 / (1 - q^i t^j z)`, with `q = X 0`,
`t = X 1`, `z = X 2`; the product converges and the series sums to it. -/
theorem hasSum_doubleEulerian_tprod :
    Multipliable (fun ij : ℕ × ℕ =>
        (1 - X 0 ^ ij.1 * X 1 ^ ij.2 * X 2 : MvPowerSeries (Fin 3) ℚ)⁻¹) ∧
      HasSum (fun n : ℕ =>
          (∑ w : Equiv.Perm (Fin n), X 0 ^ imaj w * X 1 ^ maj ⇑w : MvPowerSeries (Fin 3) ℚ) *
            X 2 ^ n * (bracketFactorial (X 0) n * bracketFactorial (X 1) n)⁻¹)
        (∏' ij : ℕ × ℕ, (1 - X 0 ^ ij.1 * X 1 ^ ij.2 * X 2 : MvPowerSeries (Fin 3) ℚ)⁻¹) :=
  sorry

open scoped MvPowerSeries.WithPiTopology in
/-- Corollary 7.23.9, the exponential form (p. 385):
`∑_{n ≥ 0} F_n(q, t) zⁿ / ([n]!_q [n]!_t) = exp ∑_{n ≥ 1} (1/n) zⁿ / ((1 - qⁿ)(1 - tⁿ))`, with
`q = X 0`, `t = X 1`, `z = X 2`: the inner series has a sum `S` (constant term `0`), and the
double Eulerian series sums to `exp S`. -/
theorem hasSum_doubleEulerian_exp :
    ∃ S : MvPowerSeries (Fin 3) ℚ,
      HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℚ)⁻¹ •
          (X 2 ^ (n + 1) * ((1 - X 0 ^ (n + 1)) * (1 - X 1 ^ (n + 1)))⁻¹ :
            MvPowerSeries (Fin 3) ℚ)) S ∧
      HasSum (fun n : ℕ =>
          (∑ w : Equiv.Perm (Fin n), X 0 ^ imaj w * X 1 ^ maj ⇑w : MvPowerSeries (Fin 3) ℚ) *
            X 2 ^ n * (bracketFactorial (X 0) n * bracketFactorial (X 1) n)⁻¹)
        ((PowerSeries.exp ℚ).subst S) :=
  sorry

end

section

open Finset

/-- **Greene's theorem** (Theorem 7.23.13, p. 387): if `sh(w) = (λ_1, λ_2, …)`, then for every
`i ≥ 1`, `λ_1 + ⋯ + λ_i` is the length of the longest subsequence of `w` that is a union of `i`
increasing subsequences. -/
theorem sum_rowLen_rskShape_eq_maxIncUnionLength {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : 1 ≤ i) :
    ∑ r ∈ Finset.range i, (rskShape w).rowLen r = maxIncUnionLength ⇑w i :=
  sorry

end

section

open Finset
noncomputable section

/-- Theorem 7.22.1, (7.112) (pp. 379-380): `∑_π q^{|π|} = 1 / ∏_{u ∈ λ} (1 - q^{h(u)})`, the sum
over the weak reverse plane partitions `π` of shape `λ`, stated as a product equal to `1`. -/
theorem weakRPPGenFun_mul_prod_one_sub_X_pow_hookLength (R : Type*) [CommRing R]
    (μ : YoungDiagram) :
    weakRPPGenFun R μ * ∏ c ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ c) = 1 :=
  sorry

/-- Theorem 7.22.1, the parenthetical of p. 380: for reverse plane partitions with all entries
positive, `∑_π q^{|π|} = q^{|λ|} / ∏_{u ∈ λ} (1 - q^{h(u)})`, stated as a product. -/
theorem rppGenFun_mul_prod_one_sub_X_pow_hookLength (R : Type*) [CommRing R]
    (μ : YoungDiagram) :
    rppGenFun R μ * ∏ c ∈ μ.cells, (1 - PowerSeries.X ^ hookLength μ c) =
      PowerSeries.X ^ μ.cells.card :=
  sorry

end
end

section

open MvPowerSeries Finset
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Burnside's lemma** (Lemma 7.24.5, p. 394): for a group `G` of permutations of a finite
set `Y`, the number of orbits is the average number of fixed points,
`#(Y/G) = (1/#G) ∑_{w ∈ G} #Fix(w)`. -/
theorem card_orbitRel_quotient_eq_inv_card_mul_sum_card_fixedBy {Y : Type*}
    (G : Subgroup (Equiv.Perm Y)) [Fintype G]
    [Fintype (MulAction.orbitRel.Quotient G Y)] [∀ w : G, Fintype (MulAction.fixedBy Y w)] :
    (Fintype.card (MulAction.orbitRel.Quotient G Y) : ℚ) =
      (Fintype.card G : ℚ)⁻¹ * ∑ w : G, (Fintype.card (MulAction.fixedBy Y w) : ℚ) :=
  sorry

open Classical in
/-- **Pólya's theorem** (Theorem 7.24.4, p. 394): for a subgroup `G` of `𝔖_S`, the cycle
indicator `Z_G` equals the pattern inventory `F_G`. -/
theorem cycleIndicatorOf_eq_patternInventory (G : Subgroup (Equiv.Perm S)) :
    cycleIndicatorOf (univ.filter (· ∈ G)) = patternInventory G :=
  sorry

open Classical in
/-- The number `N_G(m)` of inequivalent colorings of `S` with `m` colors is
`(1/#G) ∑_{w ∈ G} m^{c(w)}`, `c(w)` the number of cycles of `w`, fixed points included
(Corollary 7.24.6, p. 395). -/
theorem card_orbitRel_quotient_fin_eq (G : Subgroup (Equiv.Perm S)) (m : ℕ) :
    (Nat.card (@MulAction.orbitRel.Quotient G (S → Fin m) _ arrowAction) : ℚ) =
      (Fintype.card G : ℚ)⁻¹ * ∑ w : G, (m : ℚ) ^ numCycles (w : Equiv.Perm S) :=
  sorry

end
end

section

open Finset
open scoped List

/-- **Proposition 7.23.10** (p. 386). For `w ∈ 𝔖_n` with `m = is(w)` and `w →RSK (P, Q)`, the
first row of `P` is `r_1(w), r_2(w), …, r_m(w)`; in particular each of `r_1(w), …, r_m(w)` is
defined. Values are shifted down by one on both sides. -/
theorem rsk_firstRow_eq_rTerm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ((rsk (permNatMatrix w)).1.headD []).map (fun v => (v : WithBot ℕ)) =
      (List.range (lisLength ⇑w)).map fun i => rTerm w (i + 1) :=
  sorry

/-- **Corollary 7.23.11** (p. 387). For `w ∈ 𝔖_n` with `w →RSK (P, Q)` and
`sh(P) = sh(Q) = λ = sh(w)`, the first part `λ_1` (Lean's row `0`) equals `is(w)`. -/
theorem rskShape_rowLen_zero {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (rskShape w).rowLen 0 = lisLength ⇑w :=
  sorry

/-- **Corollary 7.23.12** (p. 387). The number `g_p(n)` of permutations `w ∈ 𝔖_n` with
`is(w) = p` is `∑_{λ ⊢ n, λ_1 = p} (f^λ)²`. -/
theorem card_filter_lisLength_eq {n : ℕ} (p : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => lisLength ⇑w = p).card =
      ∑ μ ∈ univ.filter (fun μ : n.Partition => partitionPart μ 0 = p),
        numSYT (youngDiagramOf μ) ^ 2 :=
  sorry

end

section

/-- **Lemma 7.23.14** (p. 388): row insertion and column insertion commute: for a tableau `T`
with distinct entries and distinct letters `i ≠ j` not in `T`,
`j → (T ← i) = (j → T) ← i`. -/
theorem colInsert_rowInsert_comm (T : List (List ℕ)) (hT : IsDistinctTableau T) (i j : ℕ)
    (hi : i ∉ T.flatten) (hj : j ∉ T.flatten) (hij : i ≠ j) :
    colInsert j (rowInsert T i) = rowInsert (colInsert j T) i :=
  sorry

/-- **Lemma 7.23.15** (p. 388): for distinct letters `i_1, …, i_n`,
`P(i_1, …, i_n) = ((i_1 ← i_2) ← ⋯) ← i_n` equals
`P̃(i_1, …, i_n) = i_1 → ⋯ → (i_{n-1} → i_n)`; here the one-cell tableau `i_1` is `∅ ← i_1`
and `i_n` is `i_n → ∅`. -/
theorem foldl_rowInsert_eq_foldr_colInsert (l : List ℕ) (hl : l.Nodup) :
    l.foldl rowInsert [] = l.foldr colInsert [] :=
  sorry

/-- **Theorem 7.23.16** (pp. 388-389): if `w →RSK (P, Q)` and the reversed word
`w^r = w_n ⋯ w_1 →RSK (P*, Q*)`, then `P* = Pᵗ`. -/
theorem rsk_permNatMatrix_mul_revPerm_fst {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (rsk (permNatMatrix (w * Fin.revPerm))).1 = (rsk (permNatMatrix w)).1.transpose :=
  sorry

/-- **Theorem 7.23.16**, "in particular" (p. 389): `sh(w) = sh(w^r)'`. -/
theorem rskShape_eq_transpose_rskShape_mul_revPerm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rskShape w = (rskShape (w * Fin.revPerm)).transpose :=
  sorry

end

section

/-- **Definition A1.1.3** (p. 414): `v` is obtained from `u` by a Knuth transformation when one
of the two elementary Knuth moves `bca → bac`, `acb → cab` (`a < b < c`) takes `u` to `v` or `v`
to `u`. -/
theorem isKnuthTransformation_iff_knuthMove_or (u v : List ℕ) :
    IsKnuthTransformation u v ↔ KnuthMove u v ∨ KnuthMove v u :=
  sorry

/-- **Definition A1.1.5** (p. 415): the reading word of a (skew) tableau is its entries, the rows
concatenated from the bottom row to the top row, each row read from left to right. -/
theorem SkewFilling.readingWord_def (F : SkewFilling) :
    F.readingWord = (List.range (F.cells.sup Prod.fst + 1)).reverse.flatMap fun i =>
      ((List.range (F.cells.sup Prod.snd + 1)).filter fun j => decide ((i, j) ∈ F.cells)).map
        fun j => F.entry (i, j) :=
  sorry

/-- **Definition A1.2.1** (pp. 419-420): a box `b ∉ S` is marked `•` (resp. `∘`) for the skew
shape `S` when its lower or right (resp. upper or left) edge is shared with a box of `S` and
`{b} ∪ S` is a skew shape. -/
theorem isInnerBox_iff_and_isOuterBox_iff :
    (∀ (S : Finset (ℕ × ℕ)) (b : ℕ × ℕ), IsInnerBox S b ↔
      b ∉ S ∧ ((b.1 + 1, b.2) ∈ S ∨ (b.1, b.2 + 1) ∈ S) ∧ IsSkewShape (insert b S)) ∧
    ∀ (S : Finset (ℕ × ℕ)) (b : ℕ × ℕ), IsOuterBox S b ↔
      b ∉ S ∧ ((0 < b.1 ∧ (b.1 - 1, b.2) ∈ S) ∨ (0 < b.2 ∧ (b.1, b.2 - 1) ∈ S)) ∧
        IsSkewShape (insert b S) :=
  sorry

/-- **Definition A1.2.2** (p. 420): jeu de taquin equivalence is the reflexive-transitive closure
of a single jeu de taquin slide into a box marked `•` or `∘`. -/
theorem jdtEquiv_def : JdtEquiv = Relation.ReflTransGen IsJdtSlide :=
  sorry

/-- **Definition A1.2.8** (pp. 425-426): `Δ Q` removes the box `(0, 0)` of `Q`, decreases the
other entries by `1` and slides into `(0, 0)`; `evac Q` is the tableau encoded by the chain of
shapes `∅, Δ^{n-1}(Q), …, Δ(Q), Q` (`n` the number of cells of `Q`). -/
theorem delta_eq_and_evac_eq :
    (∀ Q : SkewFilling,
      delta Q = jdtSlide (SkewFilling.mk' (Q.cells.erase (0, 0)) fun c => Q.entry c - 1) (0, 0)) ∧
    ∀ Q : SkewFilling,
      evac Q = ofChain (fun k => (delta^[Q.cells.card - k] Q).cells) Q.cells.card :=
  sorry

open Finset in
/-- **Definition A1.3.5** (p. 433): the standardization `st(L)` of a semistandard tableau `L` of
shape `λ/μ` puts in each cell `c` of `λ/μ` the number of cells `d` of `λ/μ` with
`(L d, column of d) < (L c, column of c)` lexicographically, and `0` off `λ/μ`. -/
theorem SkewSemistandardYoungTableau.standardization_apply {lam mu : YoungDiagram}
    (L : SkewSemistandardYoungTableau lam mu) (i j : ℕ) :
    L.standardization i j = if (i, j) ∈ lam.cells \ mu.cells then
      #{d ∈ lam.cells \ mu.cells | L.stdKey d < L.stdKey (i, j)} else 0 :=
  sorry

open Finset in
/-- **Definition A1.3.10** (pp. 436-437): a Berenstein-Zelevinsky pattern of type `(r, l, m, n)`
is an integer array `y_{ijk}` (`i, j, k < r`, `i + j + k = r`) whose sums along the interior lines
`i = c`, `j = c`, `k = c` (`1 ≤ c < r`) are `l_{r-c}`, `m_{r-c}`, `n_{r-c}`, with every partial
sum along these lines nonnegative. -/
theorem isBZPattern_iff (r : ℕ) (l m n : ℕ → ℕ)
    (y : {x : ℕ × ℕ × ℕ // x.1 < r ∧ x.2.1 < r ∧ x.2.2 < r ∧ x.1 + x.2.1 + x.2.2 = r} → ℤ) :
    IsBZPattern r l m n y ↔ ∀ c, 1 ≤ c → c < r →
      (∑ t ∈ range (r - c + 1), bzAt y c (r - c - t) t = l (r - c) ∧
        ∀ s ≤ r - c, 0 ≤ ∑ t ∈ range (s + 1), bzAt y c (r - c - t) t) ∧
      (∑ t ∈ range (r - c + 1), bzAt y t c (r - c - t) = m (r - c) ∧
        ∀ s ≤ r - c, 0 ≤ ∑ t ∈ range (s + 1), bzAt y t c (r - c - t)) ∧
      (∑ t ∈ range (r - c + 1), bzAt y (r - c - t) t c = n (r - c) ∧
        ∀ s ≤ r - c, 0 ≤ ∑ t ∈ range (s + 1), bzAt y (r - c - t) t c) :=
  sorry

/-- **Definition A2.6** (p. 447): the coefficient of `x^d` in the plethysm `g[f]` is the sum over
the degrees `k` of its coefficient in `∑_{λ ⊢ k} c_λ p_λ[f]`, `c_λ` the coordinates of the
degree-`k` part of `g` in the power-sum basis. -/
theorem coeff_plethysm (g f : MvPowerSeries ℕ ℚ) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (plethysm g f) = ∑ᶠ k : ℕ, MvPowerSeries.coeff d (plethysmDeg k g f) :=
  sorry

end

section

/-- The claim after Theorem A1.1.1 (p. 414): two permutations, possibly of different sizes, have
the same shape `sh(u) = sh(v)` if and only if `I_k(u) = I_k(v)` for all `k ≥ 1`, and if and only
if `D_l(u) = D_l(v)` for all `l ≥ 1`. -/
theorem rskShape_eq_iff {m n : ℕ} (u : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    (rskShape u = rskShape v ↔
        ∀ k, 1 ≤ k → maxIncUnionLength (⇑u) k = maxIncUnionLength (⇑v) k) ∧
      (rskShape u = rskShape v ↔
        ∀ l, 1 ≤ l → maxDecUnionLength (⇑u) l = maxDecUnionLength (⇑v) l) :=
  sorry

/-- Corollary A1.1.2 (p. 414): for any permutation `w`, the sequences
`(I_1, I_2 - I_1, I_3 - I_2, …)` and `(D_1, D_2 - D_1, D_3 - D_2, …)` define conjugate
partitions: there is a Young diagram `μ` whose row `k` (`0`-indexed, the book's part `k + 1`) has
length `I_{k+1} - I_k` and whose column `k` has length `D_{k+1} - D_k`. The differences are
stated additively, so that no truncated subtraction can hide a decrease; `I_0 = D_0 = 0` makes
the first terms `I_1` and `D_1`. -/
theorem exists_youngDiagram_maxIncUnionLength_succ {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ∃ μ : YoungDiagram, ∀ k : ℕ,
      maxIncUnionLength (⇑w) k + μ.rowLen k = maxIncUnionLength (⇑w) (k + 1) ∧
        maxDecUnionLength (⇑w) k + μ.colLen k = maxDecUnionLength (⇑w) (k + 1) :=
  sorry

/-- Corollary A1.1.9 (p. 417): let `P` be the insertion tableau of `w ∈ 𝔖_n`. Then the
permutations `w` and `reading(P)` have the same values of the parameters `I_k` and `D_k`, for all
`k`. (`P` is the row list `(rsk (permNatMatrix w)).1`; its entries are `0, …, n - 1`, the book's
`1, …, n`.) -/
theorem maxIncUnionLength_readingWord_rsk_fst {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    maxIncUnionLength (readingWord (rsk (permNatMatrix w)).1).get k =
        maxIncUnionLength (⇑w) k ∧
      maxDecUnionLength (readingWord (rsk (permNatMatrix w)).1).get k =
        maxDecUnionLength (⇑w) k :=
  sorry

end

section

/-- The Knuth transformations are exactly the four forms of (A1.124) (Definition A1.1.3, p. 414):
`v` is obtained from `u` by `⋯acb⋯ → ⋯cab⋯`, `⋯cab⋯ → ⋯acb⋯`, `⋯bac⋯ → ⋯bca⋯` or
`⋯bca⋯ → ⋯bac⋯`, with `a < b < c` and all other entries intact (the unchanged parts are `x`
and `y`). -/
theorem isKnuthTransformation_iff {u v : List ℕ} :
    IsKnuthTransformation u v ↔ ∃ x y : List ℕ, ∃ a b c : ℕ, a < b ∧ b < c ∧
      ((u = x ++ [a, c, b] ++ y ∧ v = x ++ [c, a, b] ++ y) ∨
        (u = x ++ [c, a, b] ++ y ∧ v = x ++ [a, c, b] ++ y) ∨
        (u = x ++ [b, a, c] ++ y ∧ v = x ++ [b, c, a] ++ y) ∨
        (u = x ++ [b, c, a] ++ y ∧ v = x ++ [b, a, c] ++ y)) :=
  sorry

/-- Knuth equivalence (p. 414): `u ~K v` if `v` can be obtained from `u` by a sequence of Knuth
transformations. Chapter 7's `KnuthEquiv`, the equivalence relation generated by the directed
`KnuthMove`, is the reflexive-transitive closure of the (symmetric) Knuth transformations. -/
theorem knuthEquiv_iff_reflTransGen {u v : List ℕ} :
    KnuthEquiv u v ↔ Relation.ReflTransGen IsKnuthTransformation u v :=
  sorry

/-- Theorem A1.1.4 (p. 415): permutations `u, v ∈ 𝔖_n` are Knuth equivalent if and only if their
insertion tableaux coincide. (Values `0, …, n - 1`, the book's `1, …, n`.) -/
theorem knuthEquiv_oneLineWord_iff {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    KnuthEquiv (oneLineWord u) (oneLineWord v) ↔
      (rsk (permNatMatrix u)).1 = (rsk (permNatMatrix v)).1 :=
  sorry

/-- Lemma A1.1.7 (p. 416): for any `k`, the values `I_k(w)` and `D_k(w)` are invariant under
Knuth transformations of a permutation `w ∈ 𝔖_n`: if `v` is obtained from `u` by one Knuth
transformation, then `I_k(u) = I_k(v)` and `D_k(u) = D_k(v)`. (Values `0, …, n - 1`, the book's
`1, …, n`; `k` is not shifted.) -/
theorem maxIncUnionLength_eq_and_maxDecUnionLength_eq {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : IsKnuthTransformation (oneLineWord u) (oneLineWord v)) (k : ℕ) :
    maxIncUnionLength ⇑u k = maxIncUnionLength ⇑v k ∧
      maxDecUnionLength ⇑u k = maxDecUnionLength ⇑v k :=
  sorry

/-- Corollary A1.1.11 (p. 418): the shape `sh(w)` is invariant under Knuth transformations: if
`v ∈ 𝔖_n` is obtained from `u` by one Knuth transformation, then `sh(u) = sh(v)`. (Values
`0, …, n - 1`, the book's `1, …, n`.) -/
theorem rskShape_eq_of_isKnuthTransformation {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : IsKnuthTransformation (oneLineWord u) (oneLineWord v)) :
    rskShape u = rskShape v :=
  sorry

/-- Corollary A1.1.12 (p. 418): the insertion tableau `P` of a permutation `w` is invariant under
Knuth transformations of `w`: if `v ∈ 𝔖_n` is obtained from `u` by one Knuth transformation,
then `u` and `v` have the same insertion tableau. (Values `0, …, n - 1`, the book's
`1, …, n`.) -/
theorem rsk_fst_eq_of_isKnuthTransformation {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : IsKnuthTransformation (oneLineWord u) (oneLineWord v)) :
    (rsk (permNatMatrix u)).1 = (rsk (permNatMatrix v)).1 :=
  sorry

/-- The insertion tableau of a restriction (proof of Corollary A1.1.12, p. 418): for a word `u`
with distinct letters, the insertion tableau `P_(k)` of the word `w_(k)` formed by the `k`
smallest letters `0, …, k - 1` of `u` (the book's `1, …, k`) is the tableau formed by the
entries `< k` of the insertion tableau `P` of `u` (empty rows dropped). Stated for every `k` and
every word with distinct letters (the book: `k = 1, …, n` and `u ∈ 𝔖_n`). -/
theorem insertWord_filter_lt {u : List ℕ} (hu : u.Nodup) (k : ℕ) :
    insertWord (u.filter (· < k)) = restrictRows k (insertWord u) :=
  sorry

end

section

/-- The reading word (Definition A1.1.5, p. 415) of a tableau of straight shape `λ`, read as a
filling of the cells of `λ`, is Chapter 7's reading word of its row list: the rows concatenated
bottom to top. (Cells are `0`-indexed; the entries are the tableau's own.) -/
theorem SkewFilling.readingWord_ofSSYT {lam : YoungDiagram} (T : SemistandardYoungTableau lam) :
    (SkewFilling.ofSSYT T).readingWord = EnumerativeCombinatorics.readingWord (ssytRows T) :=
  sorry

/-- Any straight-shape tableau is uniquely reconstructed from its reading word (p. 415): two
semistandard tableaux of straight shapes `μ`, `ν` with the same reading word have the same shape
and the same entries. (Stated for semistandard tableaux, as the book's "any straight-shape
tableau"; entries are the tableaux' own, no index shift.) -/
theorem sigma_eq_of_readingWord_ssytRows_eq {μ ν : YoungDiagram}
    (T : SemistandardYoungTableau μ) (U : SemistandardYoungTableau ν)
    (h : readingWord (ssytRows T) = readingWord (ssytRows U)) :
    (⟨μ, T⟩ : Σ μ : YoungDiagram, SemistandardYoungTableau μ) = ⟨ν, U⟩ :=
  sorry

/-- Theorem A1.1.6, first statement (p. 415): the Knuth equivalence class of a permutation
`u ∈ 𝔖_n` contains exactly one reading word of a straight-shape standard Young tableau `T`:
there is exactly one pair `⟨μ, T⟩`, `T` a standard Young tableau of shape `μ`, with
`u ~K reading(T)`. (Values of `u` are `0, …, n - 1` and entries of `T` are `0, …, |μ| - 1`, the
book's `1, …, n`.) -/
theorem existsUnique_knuthEquiv_readingWord {n : ℕ} (u : Equiv.Perm (Fin n)) :
    ∃! p : Σ μ : YoungDiagram, StandardYoungTableau μ,
      KnuthEquiv (oneLineWord u) (readingWord (ssytRows p.2.1)) :=
  sorry

/-- Theorem A1.1.6, second statement (p. 415): if `T` is the standard Young tableau whose reading
word lies in the Knuth class of `u ∈ 𝔖_n`, then that class consists of all permutations whose
insertion tableau is `T`: for every `v ∈ 𝔖_n`, `u ~K v` if and only if the insertion tableau of
`v` is `T`. (Values `0, …, n - 1` and entries `0, …, n - 1`, the book's `1, …, n`.) -/
theorem knuthEquiv_iff_rsk_fst_eq_ssytRows {n : ℕ} {μ : YoungDiagram} (u : Equiv.Perm (Fin n))
    (T : StandardYoungTableau μ) (hT : KnuthEquiv (oneLineWord u) (readingWord (ssytRows T.1)))
    (v : Equiv.Perm (Fin n)) :
    KnuthEquiv (oneLineWord u) (oneLineWord v) ↔ (rsk (permNatMatrix v)).1 = ssytRows T.1 :=
  sorry

/-- Lemma A1.1.8 (p. 417): any permutation `w ∈ 𝔖_n` is Knuth equivalent to the reading word of
its insertion tableau `P`, where `w →RSK (P, Q)`. (Values `0, …, n - 1`, the book's
`1, …, n`.) -/
theorem knuthEquiv_oneLineWord_readingWord {n : ℕ} (w : Equiv.Perm (Fin n)) :
    KnuthEquiv (oneLineWord w) (readingWord (rsk (permNatMatrix w)).1) :=
  sorry

/-- Lemma A1.1.10 (p. 417): if `w ∈ 𝔖_n` is the reading word of a straight-shape standard Young
tableau `T`, then `T` is the insertion tableau of `w`. (Values of `w` and entries of `T` are
`0, …, n - 1`, the book's `1, …, n`.) -/
theorem rsk_fst_eq_of_oneLineWord_eq_readingWord {n : ℕ} {μ : YoungDiagram}
    (T : StandardYoungTableau μ) (w : Equiv.Perm (Fin n))
    (hw : oneLineWord w = readingWord (ssytRows T.1)) :
    (rsk (permNatMatrix w)).1 = ssytRows T.1 :=
  sorry

end

section

/-- The entries of `evac(Q)` (pp. 425-426, the book's "by definition"): if `Q` is a standard
tableau of straight shape with `N` cells, then `evac(Q)` is a standard tableau with the cells of
`Q`, and for `j ≤ N` a cell `x` of `Q` holds an entry `< j` in `evac(Q)` if and only if `x` is a
cell of `Δ^{N-j}(Q)`. (The book's `evac(Q)_{≤ j}`, entries `1, …, j`, is the part of the entries
`0, …, j - 1` here.) -/
theorem evac_entry_lt_iff {Q : SkewFilling} (hQ : Q.IsStandard) (hQs : Q.IsStraight) :
    (evac Q).IsStandard ∧ (evac Q).cells = Q.cells ∧
      ∀ j ≤ Q.cells.card, ∀ x ∈ Q.cells,
        (evac Q).entry x < j ↔ x ∈ (delta^[Q.cells.card - j] Q).cells :=
  sorry

/-- **Proposition A1.2.9** (p. 426): the map `Q ↦ evac(Q)` is an involution on the standard
tableaux of a given straight shape. If `Q` is a standard tableau of straight shape, then
`evac(Q)` is a standard tableau of the same shape and `evac(evac(Q)) = Q`. -/
theorem evac_evac {Q : SkewFilling} (hQ : Q.IsStandard) (hQs : Q.IsStraight) :
    (evac Q).IsStandard ∧ (evac Q).cells = Q.cells ∧ evac (evac Q) = Q :=
  sorry

/-- Jeu de taquin commutes with restricting the entries to a range of values (p. 428, "jeu de
taquin is such that these operations commute with removing the entries that are less than (or
larger than) an arbitrary threshold value `a`"): if `F` is a tableau and `F ~jdt G`, then for all
`a, b` the partial tableaux of the entries `a ≤ x < b` satisfy `F|_{[a, b)} ~jdt G|_{[a, b)}`.
Removing the entries `< a` is the case `b` larger than every entry; removing the entries `≥ b` is
the case `a = 0`. -/
theorem JdtEquiv.restrictEntries {F G : SkewFilling} (hF : F.IsTableau) (h : JdtEquiv F G)
    (a b : ℕ) : JdtEquiv (F.restrictEntries a b) (G.restrictEntries a b) :=
  sorry

/-- **Theorem A1.2.10** (p. 427): if `w →RSK (P, Q)`, then `w^♯ →RSK (evac(P), evac(Q))`. -/
theorem rsk_permSharp {n : ℕ} (w : Equiv.Perm (Fin n)) :
    SkewFilling.ofRows (rsk (permNatMatrix (permSharp w))).1 =
        evac (SkewFilling.ofRows (rsk (permNatMatrix w)).1) ∧
      SkewFilling.ofRows (rsk (permNatMatrix (permSharp w))).2 =
        evac (SkewFilling.ofRows (rsk (permNatMatrix w)).2) :=
  sorry

/-- **Corollary A1.2.11**, recording half (pp. 428-429): if `w = w_1 ⋯ w_n →RSK (P, Q)`, then the
recording tableau of `w w_0 = w_n ⋯ w_1` is `evac(Q)ᵗ`. (The insertion half, `Pᵗ`, is
Theorem 7.23.16, `rsk_permNatMatrix_mul_revPerm_fst`.) -/
theorem rsk_mul_revPerm_snd {n : ℕ} (w : Equiv.Perm (Fin n)) :
    SkewFilling.ofRows (rsk (permNatMatrix (w * Fin.revPerm))).2 =
      (evac (SkewFilling.ofRows (rsk (permNatMatrix w)).2)).transpose :=
  sorry

end

section

open EnumerativeCombinatorics.SkewFilling

/-- Valid sequences of slides exist (p. 423): the boxes of every Young diagram `μ` can be removed
one corner at a time, so there is a sequence `bs` of `|μ|` inner slides into the boxes of `μ`. -/
theorem exists_isInnerSlideSeq (mu : YoungDiagram) :
    ∃ bs : List (ℕ × ℕ), IsInnerSlideSeq mu.cells bs ∧ bs.length = mu.cells.card :=
  sorry

/-- The result of a sequence of slides does not depend on their order (p. 424, by Theorem
A1.2.4): for a standard tableau `T` of shape `λ/μ` and any valid sequence `bs` of `|μ|` inner
slides into the boxes of `μ` (any recording tableau `R`), performing all the slides gives
`jdt(T)`. -/
theorem slideSeq_length_eq_rectify {lam mu : YoungDiagram}
    (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs)
    (hlen : bs.length = mu.cells.card) :
    slideSeq (ofSkewSSYT T.1) bs bs.length = rectify (ofSkewSSYT T.1) :=
  sorry

/-- The shapes of a jeu de taquin growth diagram (p. 424): for a standard tableau `T` of shape
`λ/μ` and a valid sequence `bs` of inner slides into the boxes of `μ`, every vertex `(k, j)`
(`k ≤ #bs`) is a Young diagram, and whenever one shape covers another in the diagram it is
obtained from it by adding a single box: the vertex `(k, j + 1)` is the vertex `(k, j)` plus one
box (`j < |λ/μ|`), and the vertex `(k, j)` is the vertex `(k + 1, j)` plus one box
(`k < #bs`). -/
theorem jdtGrowth_cover {lam mu : YoungDiagram} (T : SkewStandardYoungTableau lam mu)
    {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs) :
    (∀ k ≤ bs.length, ∀ j, ∃ ν : YoungDiagram,
      ν.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j) ∧
    (∀ k ≤ bs.length, ∀ j < (lam.cells \ mu.cells).card, ∃ c,
      c ∉ jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j ∧
        jdtGrowth mu.cells (ofSkewSSYT T.1) bs k (j + 1) =
          insert c (jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j)) ∧
    (∀ k < bs.length, ∀ j, ∃ c,
      c ∉ jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) j ∧
        jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j =
          insert c (jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) j)) :=
  sorry

/-- The local rule of jeu de taquin growth (Proposition A1.2.7, (A1.136)): in a rhombus of a
growth diagram with `ρ` on top, `μ` on the left, `λ` on the right and `ν` at the bottom (here
`ν = (k + 1, j)`, `μ' = (k, j)`, `lam' = (k + 1, j + 1)`, `ρ = (k, j + 1)`), `λ = μ` if `μ` is
the only shape of its size between `ν` and `ρ`, and otherwise `λ` is the unique other such shape;
and `μ ≠ λ` if and only if `[ν, ρ]` is isomorphic to a product of two `2`-element chains. -/
theorem jdtGrowth_localRule {lam mu : YoungDiagram} (T : SkewStandardYoungTableau lam mu)
    {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs) {k j : ℕ} (hk : k < bs.length)
    (hj : j < (lam.cells \ mu.cells).card) (ν μ' lam' ρ : YoungDiagram)
    (hν : ν.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) j)
    (hμ : μ'.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs k j)
    (hlam : lam'.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs (k + 1) (j + 1))
    (hρ : ρ.cells = jdtGrowth mu.cells (ofSkewSSYT T.1) bs k (j + 1)) :
    ((∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = μ'.cells.card → κ = μ') →
        lam' = μ') ∧
    ((∃ κ : YoungDiagram, ν ≤ κ ∧ κ ≤ ρ ∧ κ.cells.card = μ'.cells.card ∧ κ ≠ μ') →
        lam' ≠ μ' ∧ ν ≤ lam' ∧ lam' ≤ ρ ∧ lam'.cells.card = μ'.cells.card ∧
        ∀ κ : YoungDiagram, ν ≤ κ → κ ≤ ρ → κ.cells.card = μ'.cells.card → κ ≠ μ' →
          κ = lam') ∧
    (μ' ≠ lam' ↔ Nonempty (Set.Icc ν ρ ≃o Fin 2 × Fin 2)) :=
  sorry

/-- The symmetry of jeu de taquin (p. 425): for a standard tableau `T` of shape `λ/μ` and a
valid sequence `bs` of `|μ|` inner slides into the boxes of `μ`, the recording tableau `R`
encoded by the lower-left side `∅ = μ_{|μ|} ⊆ ⋯ ⊆ μ_0 = μ` of the growth diagram (the box
`bs[k]` holding `|μ| - 1 - k`) is `jdt(S)`, `S` the skew tableau encoded by its upper-right side,
the shapes of the vertices `(|μ|, |λ/μ|) ⊆ ⋯ ⊆ (0, |λ/μ|)`. -/
theorem rectify_upperRight_eq_recording {lam mu : YoungDiagram}
    (T : SkewStandardYoungTableau lam mu) {bs : List (ℕ × ℕ)} (hbs : IsInnerSlideSeq mu.cells bs)
    (hlen : bs.length = mu.cells.card) :
    rectify (ofChain (fun i => jdtGrowth mu.cells (ofSkewSSYT T.1) bs (bs.length - i)
        (lam.cells \ mu.cells).card) bs.length) =
      ofChain (fun i => mu.cells \ (bs.take (bs.length - i)).toFinset) bs.length :=
  sorry

end

section

/-- **Theorem A1.2.4** (the fundamental theorem of jeu de taquin, p. 421): the jeu de taquin
equivalence class of a (skew) tableau `F` contains exactly one tableau of straight shape. -/
theorem existsUnique_isStraight_jdtEquiv {F : SkewFilling} (hF : F.IsTableau) :
    ∃! U : SkewFilling, U.IsTableau ∧ U.IsStraight ∧ JdtEquiv F U :=
  sorry

/-- The rectification `rectify F` is the book's `jdt(F)` (p. 421): it is a tableau of straight
shape, jeu de taquin equivalent to `F`, and it is the only straight-shape tableau jeu de taquin
equivalent to `F`. -/
theorem rectify_spec {F : SkewFilling} (hF : F.IsTableau) :
    (rectify F).IsTableau ∧ (rectify F).IsStraight ∧ JdtEquiv F (rectify F) ∧
      ∀ U : SkewFilling, U.IsTableau → U.IsStraight → JdtEquiv F U → U = rectify F :=
  sorry

/-- **(A1.133)** (p. 421): the reading word of the rectification `jdt(T)` of a tableau `T` is
Knuth equivalent to the reading word of `T`. -/
theorem knuthEquiv_readingWord_rectify {F : SkewFilling} (hF : F.IsTableau) :
    KnuthEquiv (rectify F).readingWord F.readingWord :=
  sorry

/-- **Corollary A1.2.5** (p. 421): two standard (skew) tableaux are jeu de taquin equivalent if
and only if their reading words are Knuth equivalent. -/
theorem jdtEquiv_iff_knuthEquiv {F G : SkewFilling} (hF : F.IsStandard) (hG : G.IsStandard) :
    JdtEquiv F G ↔ KnuthEquiv F.readingWord G.readingWord :=
  sorry

/-- **Corollary A1.2.6** (p. 422): for a permutation `w = w_1 ⋯ w_n ∈ 𝔖_n`, the rectification
`jdt(T_w)` of the antidiagonal skew tableau `T_w` (`w_1` bottom left, `w_n` top right) is the
insertion tableau of `w`. -/
theorem rectify_antidiagonalOfPerm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    rectify (antidiagonalOfPerm w) = SkewFilling.ofRows (rsk (permNatMatrix w)).1 :=
  sorry

end

section

/-- A jeu de taquin slide of a tableau is a tableau (p. 420, "The resulting tableau (indeed, it
will be an SYT) is `jdt_b(T)`"): if `F` is a tableau and `b` is a box marked `•` or `∘` for it,
then `jdt_b(F)` is a tableau with the same set of entries. The book's claim is for standard
tableaux; here `F` is any tableau with distinct entries. -/
theorem SkewFilling.IsTableau.jdtSlide {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b ∨ IsOuterBox F.cells b) :
    (EnumerativeCombinatorics.jdtSlide F b).IsTableau ∧
      (EnumerativeCombinatorics.jdtSlide F b).cells.image
          (EnumerativeCombinatorics.jdtSlide F b).entry = F.cells.image F.entry :=
  sorry

/-- A jeu de taquin slide of a standard tableau is a standard tableau (p. 420, "indeed, it will be
an SYT"): if `F` is a standard tableau and `b` is a box marked `•` or `∘` for it, then `jdt_b(F)`
is standard. -/
theorem SkewFilling.IsStandard.jdtSlide {F : SkewFilling} (hF : F.IsStandard) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b ∨ IsOuterBox F.cells b) :
    (EnumerativeCombinatorics.jdtSlide F b).IsStandard :=
  sorry

/-- A jeu de taquin slide can be reversed by a slide into the box it vacated (p. 420): let `F` be
a tableau, `b` a box marked `•` or `∘` for it, and `c` the box vacated at the end of the slide of
`F` into `b`. If `b` is marked `•` (an inner slide, which ends at the outer boundary), then `c` is
marked `∘` for `jdt_b(F)`; if `b` is marked `∘`, then `c` is marked `•` for `jdt_b(F)`; and in
both cases `jdt_c(jdt_b(F)) = F`. -/
theorem jdtSlide_slideHole {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b ∨ IsOuterBox F.cells b) :
    (IsInnerBox F.cells b → IsOuterBox (jdtSlide F b).cells (slideHole F b)) ∧
      (IsOuterBox F.cells b → IsInnerBox (jdtSlide F b).cells (slideHole F b)) ∧
      jdtSlide (jdtSlide F b) (slideHole F b) = F :=
  sorry

/-- Jeu de taquin equivalence is symmetric (p. 420, "Note that `~jdt` is a symmetric (and
obviously transitive) relation, since any jeu de taquin slide can be reversed"): if `F` is a
tableau and `G` is obtained from `F` by a sequence of jeu de taquin slides, then `F` is obtained
from `G` by a sequence of jeu de taquin slides. (Transitivity is `Relation.ReflTransGen.trans`.) -/
theorem JdtEquiv.symm {F G : SkewFilling} (hF : F.IsTableau) (h : JdtEquiv F G) :
    JdtEquiv G F :=
  sorry

/-- Lemma A1.2.3 (p. 420): each jeu de taquin slide converts the reading word of a tableau into a
Knuth-equivalent one, `reading(jdt_b(T)) ~K reading(T)`. Here `F` is a tableau with distinct
entries and `b` a box marked `•` or `∘` for it. -/
theorem knuthEquiv_readingWord_jdtSlide {F : SkewFilling} (hF : F.IsTableau) {b : ℕ × ℕ}
    (hb : IsInnerBox F.cells b ∨ IsOuterBox F.cells b) :
    KnuthEquiv (jdtSlide F b).readingWord F.readingWord :=
  sorry

end

section

open Finset

/-- **Theorem A1.3.1** (the Littlewood-Richardson rule: jeu de taquin version, p. 429). For a
standard Young tableau `P` of shape `ν`, the Littlewood-Richardson coefficient `c^λ_{μν}` is the
number of standard tableaux of shape `λ/μ` that are jeu de taquin equivalent to `P`. (Entries are
`0`-based, the book's entries shifted by one; both sides are `0` unless `μ ⊆ λ` and
`|μ| + |ν| = |λ|`.) -/
theorem lrCoeff_eq_card_jdtEquiv (lam mu nu : YoungDiagram) (P : StandardYoungTableau nu) :
    lrCoeff lam mu nu =
      (Nat.card {T : SkewStandardYoungTableau lam mu //
        JdtEquiv (SkewFilling.ofSkewSSYT T.1) (SkewFilling.ofSSYT P.1)} : ℚ) :=
  sorry

end

section

open Finset
variable {lam mu : YoungDiagram}

/-- A block of the standardization of a tableau of type `ν` reads as an increasing word (p. 433:
"the numbers increase left-to-right within each of these horizontal strips"): for `L` of type `ν`,
the partial tableau of `st(L)` formed by the entries `N_i ≤ x < N_{i+1}` (the book's
`N_{i-1} + 1, …, N_i` for its `i + 1`) has as cells the cells where `L` holds `i`, and its reading
word is `N_i, N_i + 1, …, N_{i+1} - 1`. -/
theorem restrictEntries_standardization_cells_and_readingWord {n : ℕ} (nu : n.Partition)
    (L : SkewSemistandardYoungTableau lam mu) (hL : ∀ k, L.content k = partitionPart nu k)
    (i : ℕ) :
    ((SkewFilling.ofSkewSSYT L.standardization).restrictEntries (rowStart (youngDiagramOf nu) i)
        (rowStart (youngDiagramOf nu) (i + 1))).cells =
        {c ∈ lam.cells \ mu.cells | L c.1 c.2 = i} ∧
      ((SkewFilling.ofSkewSSYT L.standardization).restrictEntries (rowStart (youngDiagramOf nu) i)
        (rowStart (youngDiagramOf nu) (i + 1))).readingWord =
        List.range' (rowStart (youngDiagramOf nu) i) (partitionPart nu i) :=
  sorry

/-- Lemma A1.3.6 (p. 433), corrected: a standard tableau `T` of shape `λ/μ` with `|λ/μ| = |ν|`
is the standardization of a Littlewood-Richardson tableau of type `ν` iff for `i = 1, …, k`
(`k = ℓ(ν)`, `N_{k+1} = N_k`) the partial tableaux of the entries `N_{i-1} + 1, …, N_{i+1}` of `T`
and of `P_ν` are jeu de taquin equivalent (A1.150); `0`-indexed, the windows are
`rowStart i ≤ x < rowStart (i + 2)`, `i < k`. As printed (`i ≤ k - 1`, no size condition) it is
false: for `ν = (2)` the column `0/1` satisfies it but is no such standardization. -/
theorem exists_isLRTableau_standardization_iff_jdtEquiv_restrictEntries {n : ℕ}
    (nu : n.Partition) (hn : (lam.cells \ mu.cells).card = n)
    (T : SkewStandardYoungTableau lam mu) :
    (∃ L : SkewSemistandardYoungTableau lam mu, IsLRTableau nu L ∧ L.standardization = T.1) ↔
      ∀ i < (youngDiagramOf nu).colLen 0,
        JdtEquiv
          ((SkewFilling.ofSkewSSYT T.1).restrictEntries (rowStart (youngDiagramOf nu) i)
            (rowStart (youngDiagramOf nu) (i + 2)))
          ((rowFilling (youngDiagramOf nu)).restrictEntries (rowStart (youngDiagramOf nu) i)
            (rowStart (youngDiagramOf nu) (i + 2))) :=
  sorry

/-- Lemma A1.3.7 (p. 434): the set `st(𝓛_ν)` of standardizations of Littlewood-Richardson
tableaux of type `ν` coincides with the jeu de taquin equivalence class of `P_ν`. Stated per
shape: a standard tableau `T` of shape `λ/μ` is the standardization of a Littlewood-Richardson
tableau of shape `λ/μ` and type `ν` if and only if `T` is jeu de taquin equivalent to `P_ν`.
(Standard entries are `0`-indexed on both sides.) -/
theorem exists_isLRTableau_standardization_iff_jdtEquiv {n : ℕ} (nu : n.Partition)
    (T : SkewStandardYoungTableau lam mu) :
    (∃ L : SkewSemistandardYoungTableau lam mu, IsLRTableau nu L ∧ L.standardization = T.1) ↔
      JdtEquiv (SkewFilling.ofSkewSSYT T.1) (rowFilling (youngDiagramOf nu)) :=
  sorry

/-- The Littlewood-Richardson rule (Theorem A1.3.3, p. 432): the Littlewood-Richardson
coefficient `c^λ_{μν}` is the number of semistandard tableaux of shape `λ/μ` and type `ν` whose
reverse reading word is a lattice permutation (with the letters `0, 1, …` for the book's
`1, 2, …`). -/
theorem lrCoeff_eq_card_isLRTableau {n : ℕ} (nu : n.Partition) :
    lrCoeff lam mu (youngDiagramOf nu) =
      Nat.card {T : SkewSemistandardYoungTableau lam mu // IsLRTableau nu T} :=
  sorry

end

section

variable {lam mu kap rho : YoungDiagram}

/-- Theorem A1.3.8 (p. 435): for skew shapes `θ = λ/μ` and `σ = κ/ρ`, the intertwining number
`⟨s_θ, s_σ⟩` is the number of bijections `f : θ → σ` such that (i) if `a` is weakly northwest of
`b`, then `f(a)` is weakly southwest of `f(b)`, and (ii) if `f(a)` is weakly northwest of `f(b)`,
then `a` is weakly southwest of `b`. The book states it without proof (Fomin-Greene, a version of a
result of Zelevinsky). Cells are `0`-indexed. The hypotheses `μ ⊆ λ`, `ρ ⊆ κ` make `θ` and `σ`
skew shapes: `s_{λ/μ} = 0` when `μ ⊄ λ`, while the set `λ \ μ` of cells need not be empty. -/
theorem hallInner_skewSchurFun_eq_card_equiv (h₁ : mu ≤ lam) (h₂ : rho ≤ kap) :
    hallInner ℚ (skewSchurFun ℚ lam mu) (skewSchurFun ℚ kap rho) =
      Nat.card {f : SkewCells lam mu ≃ SkewCells kap rho //
        ∀ a b, (IsWeaklyNW a.1 b.1 → IsWeaklySW (f a).1 (f b).1) ∧
          (IsWeaklyNW (f a).1 (f b).1 → IsWeaklySW a.1 b.1)} :=
  sorry

/-- Theorem A1.3.9 (p. 435): for skew shapes `θ = λ/μ` and `σ = κ/ρ`, the intertwining number
`⟨s_θ, s_σ⟩` is the number of pairs `(P, Q)` of standard Young tableaux of shapes `θ` and `σ` whose
reverse reading words are permutations inverse to each other. The book states it without proof
(Kerov; Garsia-Remmel). Entries are `0`-indexed, so the reverse reading words are permutations of
`0, …, N - 1`. No hypothesis `μ ⊆ λ`, `ρ ⊆ κ` is needed: otherwise there is no standard tableau of
that shape and both sides are `0`. -/
theorem hallInner_skewSchurFun_eq_card_inverseWords :
    hallInner ℚ (skewSchurFun ℚ lam mu) (skewSchurFun ℚ kap rho) =
      Nat.card {PQ : SkewStandardYoungTableau lam mu × SkewStandardYoungTableau kap rho //
        AreInverseWords (revReadingWord PQ.1.1) (revReadingWord PQ.2.1)} :=
  sorry

/-- Theorem A1.3.11 (p. 437): for partitions `λ`, `μ`, `ν` with at most `r` parts and
`|λ| = |μ| + |ν|`, the Littlewood-Richardson coefficient `c^λ_{μν}` is the number of
Berenstein-Zelevinsky patterns of type `(r, l, m, n)`, with `l`, `m`, `n` given by (A1.151); in
particular there are finitely many such patterns. The book states it without proof
(Berenstein-Zelevinsky). The vectors are indexed by the book's `1, …, r - 1`, and the pattern by
`{(i, j, k) : 0 ≤ i, j, k < r, i + j + k = r}`, with the line directions of `IsBZPattern`. -/
theorem lrCoeff_eq_card_isBZPattern {N a b r : ℕ} (lam : N.Partition) (mu : a.Partition)
    (nu : b.Partition) (hlam : lam.parts.card ≤ r) (hmu : mu.parts.card ≤ r)
    (hnu : nu.parts.card ≤ r) (h : N = a + b) :
    lrCoeff (youngDiagramOf lam) (youngDiagramOf mu) (youngDiagramOf nu) =
        Nat.card {y // IsBZPattern r (bzL r lam) (bzM mu) (bzM nu) y} ∧
      Finite {y // IsBZPattern r (bzL r lam) (bzM mu) (bzM nu) y} :=
  sorry

end

section

open MvPolynomial _root_.Module
variable {n : ℕ}

/-- **Theorem A2.4 (I)** (p. 442): every rational representation `φ` of `GL(n, ℂ)` is completely
reducible (every invariant subspace has an invariant complement); hence `φ` is a direct sum of
irreducible representations: there are finitely many irreducible subrepresentations `U_1, …, U_k`
with `W = U_1 ⊕ ⋯ ⊕ U_k` (an internal direct sum). -/
theorem isCompletelyReducible_and_exists_isInternal_of_isRationalRep
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) :
    IsCompletelyReducible ρ ∧
      ∃ (k : ℕ) (U : Fin k → Subrepresentation ρ),
        (∀ i, (U i).toRepresentation.IsIrreducible) ∧
          DirectSum.IsInternal fun i => (U i).toSubmodule :=
  sorry

/-- **Theorem A2.4 (II)** (p. 442): two rational representations `φ`, `φ'` of `GL(n, ℂ)` are
equivalent if and only if `char φ = char φ'`. (Rationality is needed on both sides: the
character does not detect non-rational representations, p. 441.) -/
theorem nonempty_equiv_iff_charLaurent_eq
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {ρ' : Representation ℂ (GL (Fin n) ℂ) V'}
    (hρ : IsRationalRep ρ) (hρ' : IsRationalRep ρ') :
    Nonempty (ρ.Equiv ρ') ↔ charLaurent ρ = charLaurent ρ' :=
  sorry

/-- **Theorem A2.4 (III)**, first sentence (p. 442): an irreducible rational representation `φ` of
`GL(n, ℂ)` is homogeneous, of some degree `m ∈ ℤ`, and `char φ` is a symmetric Laurent polynomial
in `x_1, …, x_n`, homogeneous of degree `m`. -/
theorem exists_isHomogeneousRep_of_isIrreducible
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) (hirr : ρ.IsIrreducible) :
    ∃ m : ℤ, IsHomogeneousRep ρ m ∧ IsSymmetricLaurent (charLaurent ρ) ∧
      IsHomogeneousLaurent (charLaurent ρ) m :=
  sorry

/-- **Theorem A2.4 (III)**, "Hence" (p. 442): if `ψ` is a homogeneous polynomial representation of
`GL(n, ℂ)` of degree `m ∈ ℤ`, then `char ψ ∈ Λ_n^m`: it is a symmetric polynomial `f` in
`x_1, …, x_n` (here with complex coefficients), homogeneous of degree `m`: every monomial `x^s`
occurring in `f` has `|s| = m`. For `m ≥ 0` this says `f.IsHomogeneous m`; for `m < 0` it forces
`f = 0` (a homogeneous polynomial representation of negative degree has character `0`). -/
theorem exists_symmetric_isHomogeneous_charLaurent_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ψ : Representation ℂ (GL (Fin n) ℂ) V} (m : ℤ) (hψ : IsPolynomialRep ψ)
    (hm : IsHomogeneousRep ψ m) :
    ∃ f ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℂ,
      (∀ s : Fin n →₀ ℕ, MvPolynomial.coeff s f ≠ 0 → ((Finsupp.degree s : ℕ) : ℤ) = m) ∧
        charLaurent ψ = toLaurentMv n f :=
  sorry

/-- **Theorem A2.4 (IV)**, the main result (p. 442): the irreducible polynomial representations
`φ^λ` of `GL(n, ℂ)` can be indexed by the partitions `λ` of length at most `n` so that
`char φ^λ = s_λ(x_1, …, x_n)`. That is: (i) for every `λ` with `ℓ(λ) ≤ n` there is an irreducible
polynomial representation with character `s_λ(x_1, …, x_n)`; (ii) every irreducible polynomial
representation has character `s_λ(x_1, …, x_n)` for some `λ` with `ℓ(λ) ≤ n`; (iii) distinct such
`λ` have distinct `s_λ(x_1, …, x_n)` (so, by (II), inequivalent `φ^λ`). -/
theorem irreducible_polynomialRep_classification :
    (∀ lam : YoungDiagram, lam.colLen 0 ≤ n → ∃ X : FDRep ℂ (GL (Fin n) ℂ),
      IsPolynomialRep X.ρ ∧ Representation.IsIrreducible X.ρ ∧
        charLaurent X.ρ = toLaurentMv n (schurPoly ℂ n lam)) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ (GL (Fin n) ℂ) W), IsPolynomialRep σ → σ.IsIrreducible →
        ∃ lam : YoungDiagram, lam.colLen 0 ≤ n ∧
          charLaurent σ = toLaurentMv n (schurPoly ℂ n lam)) ∧
    (∀ lam mu : YoungDiagram, lam.colLen 0 ≤ n → mu.colLen 0 ≤ n →
      schurPoly ℂ n lam = schurPoly ℂ n mu → lam = mu) :=
  sorry

/-- **Theorem A2.4 (V)** (p. 442): every irreducible rational representation `φ` of `GL(n, ℂ)` is
of the form `φ(A) = (det A)^m φ'(A)` for some `m ∈ ℤ` and some irreducible polynomial
representation `φ'` (on the same space); hence `char φ = (x_1 ⋯ x_n)^m char φ'`. The Laurent
monomial `(x_1 ⋯ x_n)^m` is `x^a` with `a = (m, …, m)`. -/
theorem exists_det_zpow_smul_polynomialRep
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) (hirr : ρ.IsIrreducible) :
    ∃ (m : ℤ) (ρ' : Representation ℂ (GL (Fin n) ℂ) V),
      IsPolynomialRep ρ' ∧ ρ'.IsIrreducible ∧
        (∀ g : GL (Fin n) ℂ, ρ g = ((Matrix.GeneralLinearGroup.det g ^ m : ℂˣ) : ℂ) • ρ' g) ∧
        charLaurent ρ =
          AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm fun _ => m) (1 : ℂ) *
            charLaurent ρ' :=
  sorry

/-- The multiplicity formula after Theorem A2.4 (pp. 442-443): for a polynomial representation
`φ` of `GL(n, ℂ)` and `ℓ(λ) ≤ n`, the multiplicity `dim Hom_GL(X, φ)` of `φ^λ` in `φ` is
`⟨char φ, s_λ⟩`, where `X` is any irreducible polynomial representation with character
`s_λ(x_1, …, x_n)`, `char φ` is taken as a polynomial `f` with rational coefficients, and `⟨ , ⟩`
is the scalar product `⟨ , ⟩_n` of Section 7.15 making the `s_λ(x_1, …, x_n)` orthonormal. -/
theorem multiplicity_eq_schurScalarProduct
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsPolynomialRep ρ)
    {lam : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    {X : Representation ℂ (GL (Fin n) ℂ) W} (hX : IsPolynomialRep X) (hXirr : X.IsIrreducible)
    (hXchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam))
    {B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ)} (hB : IsSchurScalarProduct n B)
    {f : MvPolynomial (Fin n) ℚ}
    (hf : charLaurent ρ = toLaurentMv n (MvPolynomial.map (algebraMap ℚ ℂ) f)) :
    (multiplicity X ρ : ℚ) = B f (schurPoly ℚ n lam) :=
  sorry

end

section

open MvPolynomial _root_.Module
noncomputable section
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Polynomiality does not depend on the ordered bases (p. 440, "it is clear that the notion of
polynomial … representation is independent of the choice of ordered bases of `V` and `W`"): for
any ordered basis `b` of the representation space and any change of basis `P` of `ℂ^n`, `φ` is
polynomial if and only if every entry of the matrix of `φ(A)` in `b` is a fixed polynomial in the
entries of `P A P⁻¹` (the matrix of `A` in the basis given by `P`; `P = 1` is the standard
basis). -/
theorem isPolynomialRep_iff_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V)
    (P : GL (Fin n) ℂ) (ρ : Representation ℂ (GL (Fin n) ℂ) V) :
    IsPolynomialRep ρ ↔ ∀ i j : ι, ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g : GL (Fin n) ℂ, LinearMap.toMatrix b b (ρ g) i j = eval (glEntries (P * g * P⁻¹)) p :=
  sorry

/-- Rationality does not depend on the ordered bases (p. 440, the rational half of the same
remark): for any ordered basis `b` of the representation space and any change of basis `P` of
`ℂ^n`, `φ` is rational if and only if every entry of the matrix of `φ(A)` in `b` is a fixed
rational function `p/q` of the entries of `P A P⁻¹`, with `q` nonvanishing on `GL(n, ℂ)`. -/
theorem isRationalRep_iff_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V)
    (P : GL (Fin n) ℂ) (ρ : Representation ℂ (GL (Fin n) ℂ) V) :
    IsRationalRep ρ ↔ ∀ i j : ι, ∃ p q : MvPolynomial (Fin n × Fin n) ℂ,
      ∀ g : GL (Fin n) ℂ, eval (glEntries (P * g * P⁻¹)) q ≠ 0 ∧
        LinearMap.toMatrix b b (ρ g) i j * eval (glEntries (P * g * P⁻¹)) q =
          eval (glEntries (P * g * P⁻¹)) p :=
  sorry

end
end

section

open MvPolynomial _root_.Module
noncomputable section
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [FiniteDimensional ℂ V]

/-- Proposition A2.3, first part (p. 442): a homogeneous rational representation `φ` of dimension
`N` and degree `m` has a multiset `M_φ` of `N` Laurent monomials `x^a` of degree `m`
(`∑ a_i = m`) such that, whenever `A ∈ GL(n, ℂ)` has eigenvalues `θ_1, …, θ_n`, the eigenvalues of
`φ(A)` are the `θ^a`, `x^a ∈ M_φ`. -/
theorem exists_isWeightMultiset_of_isHomogeneousRep {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {m : ℤ} (hm : IsHomogeneousRep ρ m) :
    ∃ M : Multiset (Fin n →₀ ℤ), Multiset.card M = finrank ℂ V ∧
      (∀ a ∈ M, ∑ i, a i = m) ∧ IsWeightMultiset ρ M :=
  sorry

/-- Proposition A2.3, "Moreover" (p. 442): if `φ` is polynomial, the Laurent monomials `x^a` of
its weight multiset are actual monomials, `a_i ≥ 0`. The book assumes `φ` homogeneous as well;
that hypothesis is dropped here (a polynomial representation is the direct sum of its homogeneous
parts, each polynomial). -/
theorem nonneg_of_mem_of_isWeightMultiset {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsPolynomialRep ρ) {M : Multiset (Fin n →₀ ℤ)} (hM : IsWeightMultiset ρ M) :
    ∀ a ∈ M, ∀ i, 0 ≤ a i :=
  sorry

/-- The weight multiset `M_φ` is unique (implicit in (A2.153), p. 442, which defines `char φ`
from it). -/
theorem isWeightMultiset_unique {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {M M' : Multiset (Fin n →₀ ℤ)} (hM : IsWeightMultiset ρ M) (hM' : IsWeightMultiset ρ M') :
    M = M' :=
  sorry

/-- Every rational representation `φ`, homogeneous or not, has a weight multiset of cardinality
`dim φ` (p. 442: (A2.153) defines `char φ` through `M_φ` for every rational `φ`, while
Proposition A2.3 provides `M_φ` only for homogeneous `φ`; this fills the gap). -/
theorem exists_isWeightMultiset {ρ : Representation ℂ (GL (Fin n) ℂ) V} (hρ : IsRationalRep ρ) :
    ∃ M : Multiset (Fin n →₀ ℤ), Multiset.card M = finrank ℂ V ∧ IsWeightMultiset ρ M :=
  sorry

/-- The character `charLaurent φ` is the book's `char φ = ∑_{x^a ∈ M_φ} x^a` ((A2.153), p. 442)
for a rational `φ`: it is the sum of the monomials of a weight multiset of `φ`. Rationality is
needed: the continuous representation `A ↦ [[1, log |det A|], [0, 1]]` of p. 441 has weight
multiset `{0, 0}`, while its only torus weight space is the line spanned by the first basis
vector, so `charLaurent` is `1`. -/
theorem exists_isWeightMultiset_charLaurent_eq {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) :
    ∃ M : Multiset (Fin n →₀ ℤ), IsWeightMultiset ρ M ∧
      charLaurent ρ = (M.map fun a => AddMonoidAlgebra.single a (1 : ℂ)).sum :=
  sorry

/-- The value of the character at the eigenvalues is the trace (p. 442, "Thus"): if `φ` is
rational and `A ∈ GL(n, ℂ)` has eigenvalues `θ_1, …, θ_n`, then `(char φ)(θ) = tr φ(A)`. -/
theorem laurentEval_charLaurent_eq_trace {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {g : GL (Fin n) ℂ} {θ : Fin n → ℂˣ}
    (hθ : AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ) :
    laurentEval θ (charLaurent ρ) = LinearMap.trace ℂ V (ρ g) :=
  sorry

/-- The character of a direct sum (p. 442, "an immediate consequence of this definition"): if
`φ = φ_1 ⊕ ⋯ ⊕ φ_m`, then `char φ = char φ_1 + ⋯ + char φ_m`. Stated for any finite family of
finite-dimensional representations; the book takes them rational, which the torus-weight
character `charLaurent` does not need. -/
theorem charLaurent_directSum {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ (GL (Fin n) ℂ) (W i)) :
    charLaurent (Representation.directSum ρ) = ∑ i, charLaurent (ρ i) :=
  sorry

end
end

section

open scoped MvPowerSeries.WithPiTopology

/-- Definition A2.6 (p. 447) in the book's form: if `f ∈ Λ` is a sum of monomials,
`f = ∑_{i ≥ 1} x^{a^i}`, and `g ∈ Λ`, then `g[f] = g(x^{a^1}, x^{a^2}, …)`, the substitution
`x_i ↦ x^{a^i}`. The monomials are the nonzero terms of the family `u`; a term `u i = 0` is
padding, so that finite sums of monomials (and `f = 0`) are covered. -/
theorem plethysm_eq_subst {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) (a : ℕ → (ℕ →₀ ℕ)) (u : ℕ → MvPowerSeries ℕ ℚ)
    (hu : ∀ i, u i = 0 ∨ (a i ≠ 0 ∧ u i = MvPowerSeries.monomial (a i) 1))
    (hsum : HasSum u f) :
    plethysm g f = MvPowerSeries.subst u g :=
  sorry

/-- The first equality of (A2.160) (p. 447): `f[p_n] = f(x_1^n, x_2^n, …)` for `f ∈ Λ` and
`n ≥ 1`. -/
theorem plethysm_psumFun_right {f : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    {n : ℕ} (hn : 0 < n) :
    plethysm f (psumFun ℚ n) = expandPow n f :=
  sorry

/-- The last equality of (A2.160) (p. 447): `p_n[f] = f(x_1^n, x_2^n, …)` for `f ∈ Λ` and
`n ≥ 1`, the property through which the book extends plethysm to all `f ∈ Λ`. -/
theorem plethysm_psumFun_left {f : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    {n : ℕ} (hn : 0 < n) :
    plethysm (psumFun ℚ n) f = expandPow n f :=
  sorry

/-- (A2.161) (p. 447): `(af + bg)[h] = af[h] + bg[h]` for `f, g, h ∈ Λ` and `a, b ∈ ℚ`. -/
theorem plethysm_smul_add_smul {f g h : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) (hh : h ∈ symmetricFunctions ℚ) (a b : ℚ) :
    plethysm (a • f + b • g) h = a • plethysm f h + b • plethysm g h :=
  sorry

/-- (A2.162) (p. 447): `(fg)[h] = f[h] · g[h]` for `f, g, h ∈ Λ`. -/
theorem plethysm_mul {f g h : MvPowerSeries ℕ ℚ} (hf : f ∈ symmetricFunctions ℚ)
    (hg : g ∈ symmetricFunctions ℚ) (hh : h ∈ symmetricFunctions ℚ) :
    plethysm (f * g) h = plethysm f h * plethysm g h :=
  sorry

end

section

/-- `char(ψφ) = (char ψ)[char φ]` (p. 448), the variables restricted to `x_1, …, x_n`: if `φ` and
`ψ` are polynomial representations, `F, G ∈ Λ_ℚ` restrict to `char φ` in `n` variables and to
`char ψ` in `N` variables, then the plethysm `G[F]` restricts in `n` variables to the character
of the composition `ψφ`. -/
theorem charLaurent_comp_eq_plethysm {n N N' : ℕ} (φ : GL (Fin n) ℂ →* GL (Fin N) ℂ)
    (ψ : GL (Fin N) ℂ →* GL (Fin N') ℂ) (hφ : IsPolynomialRep ((stdRep N).comp φ))
    (hψ : IsPolynomialRep ((stdRep N').comp ψ)) {F G : MvPowerSeries ℕ ℚ}
    (hFΛ : F ∈ symmetricFunctions ℚ) (hGΛ : G ∈ symmetricFunctions ℚ)
    (Fp : MvPolynomial (Fin n) ℂ)
    (hFp : (Fp : MvPowerSeries (Fin n) ℂ) =
      restrictVars ℂ n (MvPowerSeries.map (algebraMap ℚ ℂ) F))
    (hF : charLaurent ((stdRep N).comp φ) = toLaurentMv n Fp)
    (Gp : MvPolynomial (Fin N) ℂ)
    (hGp : (Gp : MvPowerSeries (Fin N) ℂ) =
      restrictVars ℂ N (MvPowerSeries.map (algebraMap ℚ ℂ) G))
    (hG : charLaurent ((stdRep N').comp ψ) = toLaurentMv N Gp)
    (Hp : MvPolynomial (Fin n) ℂ)
    (hHp : (Hp : MvPowerSeries (Fin n) ℂ) =
      restrictVars ℂ n (MvPowerSeries.map (algebraMap ℚ ℂ) (plethysm G F))) :
    charLaurent ((stdRep N').comp (ψ.comp φ)) = toLaurentMv n Hp :=
  sorry

end

section

open MvPolynomial
variable {n N N' : ℕ}

/-- The character of a composition ((A2.159), p. 447): if `φ : GL(V) → GL(W)` and
`ψ : GL(W) → GL(Y)` are polynomial representations with `char φ = x^{a^1} + ⋯ + x^{a^N}` and
`char ψ = g`, then `char(ψφ) = g(x^{a^1}, …, x^{a^N})`. A monomial `x^{a^i} = 1` (`a^i = 0`, a
trivial summand of `φ`) is allowed. -/
theorem charLaurent_comp_eq_aeval (φ : GL (Fin n) ℂ →* GL (Fin N) ℂ)
    (ψ : GL (Fin N) ℂ →* GL (Fin N') ℂ) (hφ : IsPolynomialRep ((stdRep N).comp φ))
    (hψ : IsPolynomialRep ((stdRep N').comp ψ)) (a : Fin N → (Fin n →₀ ℕ))
    (ha : charLaurent ((stdRep N).comp φ) =
      toLaurentMv n (∑ i, MvPolynomial.monomial (a i) 1))
    (g : MvPolynomial (Fin N) ℂ) (hg : charLaurent ((stdRep N').comp ψ) = toLaurentMv N g) :
    charLaurent ((stdRep N').comp (ψ.comp φ)) =
      toLaurentMv n (MvPolynomial.aeval (fun i => MvPolynomial.monomial (a i) 1) g) :=
  sorry

end

section

open scoped MvPowerSeries.WithPiTopology

/-- (A2.163) (p. 448): `f[-s_1] = (-1)^n ω(f)` for every `f ∈ Λⁿ`. -/
theorem plethysm_neg_psumFun_one {n : ℕ} {f : MvPowerSeries ℕ ℚ}
    (hf : f ∈ symmetricFunctionsDeg ℚ n) :
    plethysm f (-psumFun ℚ 1) = (-1 : ℚ) ^ n • omegaInvolution ℚ f :=
  sorry

/-- (A2.164) (p. 448): `(∑_{n ≥ 0} h_n)[e_1 + e_2] = ∑_λ s_λ`, the sum over all partitions `λ`.
Since `∑_n h_n` is not in `Λ`, the left side is read degree by degree as `∑_n h_n[e_1 + e_2]`:
both series converge coefficientwise, to the same sum. The book leaves to the reader that this
is equivalent to Corollary 7.13.8,
`1 / (∏_i (1 - x_i) · ∏_{i<j} (1 - x_i x_j)) = ∑_λ s_λ`. -/
theorem hasSum_plethysm_hsymmFun_esymm :
    ∃ S : MvPowerSeries ℕ ℚ,
      HasSum (fun n : ℕ => plethysm (hsymmFun ℚ n) (esymmFun ℚ 1 + esymmFun ℚ 2)) S ∧
        HasSum (fun l : Par => schurFun ℚ (youngDiagramOf l.2)) S :=
  sorry

end

section

open Finset

/-- Theorem A2.7 (p. 448): if `f` and `g` are `ℕ`-linear combinations of Schur functions, then the
plethysm `g[f]` is also an `ℕ`-linear combination of Schur functions. -/
theorem plethysm_mem_schurNatSpan {f g : MvPowerSeries ℕ ℚ} (hf : f ∈ schurNatSpan)
    (hg : g ∈ schurNatSpan) : plethysm g f ∈ schurNatSpan :=
  sorry

end

section

open MvPolynomial _root_.Module
open scoped TensorProduct
noncomputable section
variable {n : ℕ}

/-- (A2.155), p. 444: for a polynomial (or rational) representation `φ` of `GL(n, ℂ)`,
`dim φ = (char φ)(1^n)`, the character evaluated at `x_1 = ⋯ = x_n = 1`. Stated for rational
representations, which include the polynomial ones. -/
theorem finrank_eq_laurentEval_one_charLaurent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (GL (Fin n) ℂ) V) (hρ : IsRationalRep ρ) :
    (finrank ℂ V : ℂ) = laurentEval (fun _ => 1) (charLaurent ρ) :=
  sorry

/-- p. 444, after (A2.155): "Thus in particular `s_λ(1^n) = dim φ^λ`" (printed
"`dim char φ^λ`", a misprint for `dim φ^λ`). Here `φ^λ` is any polynomial representation `X` of
`GL(n, ℂ)` with `char X = s_λ(x_1, …, x_n)`, `ℓ(λ) ≤ n`; irreducibility is not needed. The right
side is Chapter 7's `s_λ(1^n)`, the evaluation of the Schur function at `n` ones. -/
theorem finrank_eq_evalOnes_schurFun {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (lam : YoungDiagram) (hlam : lam.colLen 0 ≤ n)
    (X : Representation ℂ (GL (Fin n) ℂ) V) (hX : IsPolynomialRep X)
    (hchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam)) :
    (finrank ℂ V : ℚ) = evalOnes ℚ n (schurFun ℚ lam) :=
  sorry

end
end

section

open MvPolynomial _root_.Module
variable {n : ℕ}

/-- Theorem A2.5, first sentence (p. 445): for `ℓ(λ) ≤ n`, the restriction of `φ^λ` to
`SL(n, ℂ)` remains irreducible. Here `φ^λ` is any irreducible polynomial representation `X` of
`GL(n, ℂ)` with character `s_λ(x_1, …, x_n)` (it exists and is irreducible by Theorem A2.4 (IV)). -/
theorem isIrreducible_restrictSL {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (lam : YoungDiagram) (hlam : lam.colLen 0 ≤ n) (X : Representation ℂ (GL (Fin n) ℂ) V)
    (hX : IsPolynomialRep X) (hXirr : X.IsIrreducible)
    (hXchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam)) :
    (restrictSL X).IsIrreducible :=
  sorry

/-- Theorem A2.5, second sentence (p. 445): the representations `φ^λ`, `ℓ(λ) ≤ n - 1`, are
pairwise inequivalent as representations of `SL(n, ℂ)`: if `X` and `Y` are polynomial
representations of `GL(n, ℂ)` with characters `s_λ(x_1, …, x_n)` and `s_μ(x_1, …, x_n)`,
`ℓ(λ), ℓ(μ) ≤ n - 1`, whose restrictions to `SL(n, ℂ)` are equivalent, then `λ = μ`.
(The book takes `n ≥ 1` implicitly; for `n = 0` both `λ` and `μ` are empty, so the statement
holds as written.) -/
theorem eq_of_nonempty_equiv_restrictSL {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (lam mu : YoungDiagram) (hlam : lam.colLen 0 ≤ n - 1) (hmu : mu.colLen 0 ≤ n - 1)
    (X : Representation ℂ (GL (Fin n) ℂ) V) (Y : Representation ℂ (GL (Fin n) ℂ) W)
    (hX : IsPolynomialRep X) (hY : IsPolynomialRep Y)
    (hXchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam))
    (hYchar : charLaurent Y = toLaurentMv n (schurPoly ℂ n mu))
    (h : Nonempty ((restrictSL X).Equiv (restrictSL Y))) :
    lam = mu :=
  sorry

/-- Theorem A2.5, third sentence (p. 445): if `ℓ(λ) = n`, then
`φ^λ = φ^{(λ_1 - λ_n, λ_2 - λ_n, …, 0)}` as representations of `SL(n, ℂ)`. The partition `μ`
with `μ_i = λ_i - λ_n` (`i ≤ n`, so at most `n` parts) is `λ` with its `λ_n` full columns of
length `n` removed; rows are `0`-indexed, so `λ_n` is `lam.rowLen (n - 1)`. `X` and `Y` are
polynomial representations of `GL(n, ℂ)` with characters `s_λ(x_1, …, x_n)` and
`s_μ(x_1, …, x_n)`. (For `n = 0` both partitions are empty and the statement holds as written.) -/
theorem nonempty_equiv_restrictSL_of_colLen_eq {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (lam mu : YoungDiagram) (hlam : lam.colLen 0 = n)
    (hmu : ∀ i < n, mu.rowLen i + lam.rowLen (n - 1) = lam.rowLen i) (hmu' : mu.colLen 0 ≤ n)
    (X : Representation ℂ (GL (Fin n) ℂ) V) (Y : Representation ℂ (GL (Fin n) ℂ) W)
    (hX : IsPolynomialRep X) (hY : IsPolynomialRep Y)
    (hXchar : charLaurent X = toLaurentMv n (schurPoly ℂ n lam))
    (hYchar : charLaurent Y = toLaurentMv n (schurPoly ℂ n mu)) :
    Nonempty ((restrictSL X).Equiv (restrictSL Y)) :=
  sorry

/-- Theorem A2.5, fourth sentence (p. 445): every rational (in particular every polynomial)
finite-dimensional representation `σ` of `SL(n, ℂ)` is a direct sum of irreducible
representations `φ^λ`, `ℓ(λ) ≤ n - 1`: the internal direct sum of finitely many irreducible
subrepresentations, each equivalent to the restriction to `SL(n, ℂ)` of an irreducible polynomial
representation of `GL(n, ℂ)` with character `s_λ(x_1, …, x_n)`, `ℓ(λ) ≤ n - 1`. -/
theorem exists_isInternal_restrictSL {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (hσ : IsRationalRepSL σ) :
    ∃ (m : ℕ) (U : Fin m → Subrepresentation σ),
      DirectSum.IsInternal (fun i => (U i).toSubmodule) ∧
      ∀ i, (U i).toRepresentation.IsIrreducible ∧
        ∃ (lam : YoungDiagram) (X : FDRep ℂ (GL (Fin n) ℂ)), lam.colLen 0 ≤ n - 1 ∧
          IsPolynomialRep X.ρ ∧ Representation.IsIrreducible X.ρ ∧
          charLaurent X.ρ = toLaurentMv n (schurPoly ℂ n lam) ∧
          Nonempty ((U i).toRepresentation.Equiv (restrictSL X.ρ)) :=
  sorry

/-- The character of a polynomial representation `σ` of `SL(n, ℂ)` is a well-defined element of
`Ξ_n` (p. 445): there is exactly one `ξ ∈ Ξ_n` that is the class of a symmetric polynomial `f`
with `tr σ(A) = f(θ_1, …, θ_n)` whenever `θ_1, …, θ_n` are the eigenvalues of `A ∈ SL(n, ℂ)`. -/
theorem existsUnique_isCharacterSL {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (hσ : IsPolynomialRepSL σ) :
    ∃! ξ : XiRing n, IsCharacterSL σ ξ :=
  sorry

/-- The classes in `Ξ_n` of the Schur polynomials `s_λ(x_1, …, x_n)` with `ℓ(λ) ≤ n - 1` form a
`ℂ`-basis of `Ξ_n` (p. 445). (The book takes `n ≥ 1` implicitly; for `n = 0`, `e_0 - 1 = 0`,
`Ξ_0 = ℂ` and the only index is `λ = ∅` with `s_∅ = 1`, so the statement holds as written.) -/
theorem exists_basis_xiSchur :
    ∃ b : Module.Basis {lam : YoungDiagram // lam.colLen 0 ≤ n - 1} ℂ (XiRing n),
      ∀ lam, b lam = xiSchur (n := n) lam.1 :=
  sorry

/-- Two polynomial representations of `SL(n, ℂ)` are equivalent if and only if they have the same
character, regarded as lying in `Ξ_n` (p. 445): some `ξ ∈ Ξ_n` is the character of both. -/
theorem nonempty_equiv_iff_exists_isCharacterSL {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V)
    (τ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) W)
    (hσ : IsPolynomialRepSL σ) (hτ : IsPolynomialRepSL τ) :
    Nonempty (σ.Equiv τ) ↔ ∃ ξ : XiRing n, IsCharacterSL σ ξ ∧ IsCharacterSL τ ξ :=
  sorry

end

section

open _root_.Module
variable {n : ℕ}

/-- The character of a tensor product is the product of the characters (p. 446):
`char(φ ⊗ φ') = char φ · char φ'`. The book takes `φ, φ'` polynomial; this is stated for
rational ones, which is more general. Some such hypothesis is needed for the torus character
`charLaurent`: for `φ(A) = [[1, log |det A|], [0, 1]]` on `ℂ²` (p. 441's non-rational example) the
only nonzero weight space is `V_0 = ℂ e_1`, so `char φ = 1`, while `φ ⊗ φ` has the
two-dimensional `V_0 = ⟨e_1 ⊗ e_1, e_1 ⊗ e_2 - e_2 ⊗ e_1⟩`, so `char(φ ⊗ φ) = 2 ≠ 1 · 1`. -/
theorem charLaurent_tprod {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (GL (Fin n) ℂ) V} {σ : Representation ℂ (GL (Fin n) ℂ) W}
    (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ) :
    charLaurent (ρ.tprod σ) = charLaurent ρ * charLaurent σ :=
  sorry

/-- If `λ, μ, ν` are partitions of length at most `n = dim V`, then the multiplicity of `φ^λ`
in `φ^μ ⊗ φ^ν` is the Littlewood-Richardson coefficient `⟨s_λ, s_μ s_ν⟩ = c^λ_{μν}` (p. 446).
Here `φ^λ, φ^μ, φ^ν` are any irreducible polynomial representations `X, Y, Z` of `GL(n, ℂ)`
with characters `s_λ(x_1, …, x_n)`, `s_μ(x_1, …, x_n)`, `s_ν(x_1, …, x_n)`, and the multiplicity
of `X` in `Y ⊗ Z` is `dim Hom_{GL(n, ℂ)}(X, Y ⊗ Z)`. -/
theorem multiplicity_tprod_eq_lrCoeff {lam mu nu : YoungDiagram} (hlam : lam.colLen 0 ≤ n)
    (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n)
    {U V W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {X : Representation ℂ (GL (Fin n) ℂ) U} {Y : Representation ℂ (GL (Fin n) ℂ) V}
    {Z : Representation ℂ (GL (Fin n) ℂ) W}
    (hXp : IsPolynomialRep X) (hXi : X.IsIrreducible)
    (hX : charLaurent X = toLaurentMv n (schurPoly ℂ n lam))
    (hYp : IsPolynomialRep Y) (hYi : Y.IsIrreducible)
    (hY : charLaurent Y = toLaurentMv n (schurPoly ℂ n mu))
    (hZp : IsPolynomialRep Z) (hZi : Z.IsIrreducible)
    (hZ : charLaurent Z = toLaurentMv n (schurPoly ℂ n nu)) :
    (multiplicity X (Y.tprod Z) : ℚ) = lrCoeff lam mu nu :=
  sorry

end

section

variable {k m : ℕ}

/-- Theorem A2.8 (p. 449): if `χ` is the character of a representation `σ` of `𝔖_k` and `θ`
the character of a representation `ρ` of `𝔖_m`, then
`ch ind_{N(𝔖_k^m)}^{𝔖_{km}} (χ § θ) = (ch θ)[ch χ]`. The normalizer `N(𝔖_k^m)` is the image of
the injective block embedding `wreathToPerm k m` of `𝔖_k § 𝔖_m`; the characters are taken
`ℚ`-valued, as `charMap` requires (`ψ` is the `ℚ`-valued `χ^σ § χ^ρ`). -/
theorem charMap_indClassFun_wreathChar (σ : FDRep ℂ (Equiv.Perm (Fin k)))
    (ρ : FDRep ℂ (Equiv.Perm (Fin m)))
    (χ : Equiv.Perm (Fin k) → ℚ) (hχ : ∀ w, (χ w : ℂ) = σ.character w)
    (θ : Equiv.Perm (Fin m) → ℚ) (hθ : ∀ v, (θ v : ℂ) = ρ.character v)
    (ψ : Wreath k m → ℚ) (hψ : ∀ x, (ψ x : ℂ) = wreathChar σ ρ x) :
    charMap (k * m) (indClassFun (wreathToPerm k m) ψ) =
      plethysm (charMap m θ) (charMap k χ) :=
  sorry

end

section

variable {k m : ℕ}

/-- The block embedding of `𝔖_k § 𝔖_m` into `𝔖_{km}` is injective, and its image is the
normalizer `N(𝔖_k^m)` of the Young subgroup `𝔖_k^m = 𝔖_{(k, …, k)}`; thus
`N(𝔖_k^m) ≅ 𝔖_k § 𝔖_m`. -/
theorem wreathToPerm_injective_and_range (hk : 0 < k) :
    Function.Injective (wreathToPerm k m) ∧
      (wreathToPerm k m).range =
        Subgroup.normalizer
          (youngSubgroup (blockComposition k m hk) : Set (Equiv.Perm (Fin (k * m)))) :=
  sorry

/-- If the characters `χ` of `σ` and `θ` of `ρ` take rational values, then so does the character
`χ § θ` of `σ § ρ`. -/
theorem exists_rat_wreathChar (σ : FDRep ℂ (Equiv.Perm (Fin k)))
    (ρ : FDRep ℂ (Equiv.Perm (Fin m))) (χ : Equiv.Perm (Fin k) → ℚ)
    (hχ : ∀ w, (χ w : ℂ) = σ.character w) (θ : Equiv.Perm (Fin m) → ℚ)
    (hθ : ∀ v, (θ v : ℂ) = ρ.character v) :
    ∃ ψ : Wreath k m → ℚ, ∀ x, (ψ x : ℂ) = wreathChar σ ρ x :=
  sorry

end

end EnumerativeCombinatorics
