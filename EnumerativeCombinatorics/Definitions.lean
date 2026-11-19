/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib
public import EnumerativeCombinatorics.Attr

/-!
# Definitions of Chapters 1-7

The definitions in which the main results of Chapters 1, 2, 3 and 4 of Stanley, *Enumerative
Combinatorics* Vol. 1, and of Chapters 5, 6 and 7 of Vol. 2 and the appendices to Chapter 7, are
stated.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### Generating functions and words (Sections 1.1-1.2) -/

section GeneratingFunctions

open Finset

/-- The exponential generating function `∑ a n * x ^ n / n!` of a sequence `a`. -/
@[enumerative_combinatorics "def_1_1_p11_egf"]
noncomputable def egf {R : Type*} [Ring R] [Algebra ℚ R] (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => algebraMap ℚ R (1 / n.factorial) * a n

/-- Words with prescribed letter counts: the permutations `S_M` of the multiset
`M = {a ^ (m a)}`, as words of length `∑ a, m a` in which each letter `a` occurs `m a` times. -/
@[enumerative_combinatorics "def_1_2_p27_multiset_permutation"]
def wordsOf {α : Type*} [DecidableEq α] [Fintype α] (m : α → ℕ) : Finset (Fin (∑ a, m a) → α) :=
  Finset.univ.filter fun w => ∀ a, (Finset.univ.filter fun i => w i = a).card = m a

end GeneratingFunctions

/-! ### Lattice paths (Section 1.2) -/

section LatticePaths

open Finset

/-- A lattice path of length `k` in `ℤ ^ d` with steps in `S`: a sequence `v₀, …, v_k` whose
consecutive differences `v i - v (i - 1)` lie in `S`. It goes from `v 0` to `v k`. -/
@[enumerative_combinatorics "def_1_2_p28_lattice_path"]
def IsLatticePath {d k : ℕ} (S : Set (Fin d → ℤ)) (v : Fin (k + 1) → Fin d → ℤ) : Prop :=
  ∀ i : Fin k, v i.succ - v i.castSucc ∈ S

end LatticePaths

/-! ### Statistics of words and permutations (Sections 1.3-1.4) -/

section PermutationStatistics

open Finset Polynomial

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The descent set `D(w)` of a word: the 1-based positions `i` with `w i > w (i + 1)`. -/
@[enumerative_combinatorics "def_1_4_p38_descent_set"]
def descentSet (w : Fin n → α) : Finset ℕ :=
  (univ.filter fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ w j < w i).image fun i => i.val + 1

/-- The number of descents `des(w)` of a word. -/
@[enumerative_combinatorics "def_1_4_p39_eulerian"]
def des (w : Fin n → α) : ℕ := (descentSet w).card

/-- The major index `maj(w)` of a word: the sum of its descent positions. -/
@[enumerative_combinatorics "def_1_4_p41_maj"]
def maj (w : Fin n → α) : ℕ := ∑ i ∈ descentSet w, i

/-- The number of inversions `inv(w)` of a word: pairs of positions `i < j` with `w j < w i`. -/
@[enumerative_combinatorics "def_1_3_p36_inversion"]
def numInversions (w : Fin n → α) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- The left-to-right maxima of a word: the positions whose letter exceeds every earlier one. -/
@[enumerative_combinatorics "def_1_3_p30_ltr_maxima"]
def ltrMaxima (w : Fin n → α) : Finset (Fin n) := univ.filter fun i => ∀ j, j < i → w j < w i

/-- A word is alternating if `w₁ > w₂ < w₃ > ⋯`. -/
@[enumerative_combinatorics "def_1_4_p39_alternating"]
def IsAlternating (w : Fin n → α) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (Even i.val ↔ w j < w i)

instance (w : Fin n → α) : Decidable (IsAlternating w) := by
  unfold IsAlternating; infer_instance

/-- The Euler number `E_n`: the number of alternating permutations of `[n]`. -/
@[enumerative_combinatorics "def_1_4_p39_alternating"]
def eulerNumber (n : ℕ) : ℕ := (univ.filter fun w : Equiv.Perm (Fin n) => IsAlternating ⇑w).card

/-- `α_n(S)`: the number of permutations of `[n]` whose descent set is contained in `S`. -/
@[enumerative_combinatorics "def_1_4_p38_alpha_beta"]
def alphaDes (n : ℕ) (S : Finset ℕ) : ℕ :=
  (univ.filter fun w : Equiv.Perm (Fin n) => descentSet ⇑w ⊆ S).card

/-- `β_n(S)`: the number of permutations of `[n]` whose descent set is `S`. -/
@[enumerative_combinatorics "def_1_4_p38_alpha_beta"]
def betaDes (n : ℕ) (S : Finset ℕ) : ℕ :=
  (univ.filter fun w : Equiv.Perm (Fin n) => descentSet ⇑w = S).card

/-- The Eulerian polynomial `A_d(x) = ∑_{w ∈ S_d} x ^ (1 + des w)`, with `A_0(x) = 1` as the
book sets it. -/
@[enumerative_combinatorics "def_1_4_p39_eulerian"]
noncomputable def eulerianPoly : ℕ → Polynomial ℕ
  | 0 => 1
  | d + 1 => ∑ w : Equiv.Perm (Fin (d + 1)), X ^ (1 + des ⇑w)

/-- The Eulerian number `A(d, k)`: the coefficient of `x ^ k` in `A_d(x)`. -/
@[enumerative_combinatorics "def_1_4_p39_eulerian"]
noncomputable def eulerian (d k : ℕ) : ℕ := (eulerianPoly d).coeff k

/-- The number of cycles `c(w)` of a permutation, fixed points included. -/
@[enumerative_combinatorics "def_1_3_p30_cycle_type"]
def numCycles {β : Type*} [Fintype β] [DecidableEq β] (w : Equiv.Perm β) : ℕ :=
  w.partition.parts.card

/-- The signed Stirling number of the first kind `s(n, k) = (-1) ^ (n - k) c(n, k)`. -/
@[enumerative_combinatorics "def_1_3_p32_stirling_first"]
def stirlingFirstSigned (n k : ℕ) : ℤ := (-1) ^ (n - k) * (Nat.stirlingFirst n k : ℤ)

/-- The q-integer `(n) = 1 + q + ⋯ + q ^ (n - 1)`. -/
@[enumerative_combinatorics "def_1_3_p37_q_integer"]
noncomputable def qNat (R : Type*) [Semiring R] (n : ℕ) : Polynomial R := ∑ i ∈ range n, X ^ i

/-- The q-factorial `(n)! = (1)(2)⋯(n)`. -/
@[enumerative_combinatorics "def_1_3_p37_q_integer"]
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
@[enumerative_combinatorics "def_1_3_p30_standard_form"]
def standardForm (w : Equiv.Perm (Fin n)) : List (List (Fin n)) :=
  ((List.finRange n).filter fun m => decide (∀ y, w.SameCycle m y → y ≤ m)).map fun m =>
    (List.range (univ.filter fun y => w.SameCycle m y).card).map fun k => (w ^ k) m

/-- The word `ŵ` of a permutation `w`: its standard form with the parentheses erased. -/
@[enumerative_combinatorics "def_1_3_p30_standard_form"]
def fundamentalWord (w : Equiv.Perm (Fin n)) : Fin n → Fin n :=
  fun i => (standardForm w).flatten.getD i.val i

/-- `c_i(w)`: the number of cycles of length `i` of a permutation `w`, fixed points counting as
cycles of length one. The type of `w` is `(c_1(w), …, c_n(w))`. -/
@[enumerative_combinatorics "def_1_3_p30_cycle_type"]
def cycleTypeCount {β : Type*} [Fintype β] [DecidableEq β] (w : Equiv.Perm β) (i : ℕ) : ℕ :=
  w.partition.parts.count i

/-- The cycle indicator `Z_n = (1/n!) ∑_{w ∈ S_n} t_1^{c_1(w)} ⋯ t_n^{c_n(w)}`, with the variable
`t_i` being `MvPolynomial.X i`. For `n = 0` it is `1`. -/
@[enumerative_combinatorics "def_1_3_p31_cycle_indicator"]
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
@[enumerative_combinatorics "def_1_3_p36_inversion"]
def inversionTable (w : Equiv.Perm (Fin n)) : Fin n → ℕ :=
  fun i => (univ.filter fun j : Fin n => i < j ∧ w.symm j < w.symm i).card

/-- The set `T_n` of inversion tables: sequences `(a_1, …, a_n)` with `0 ≤ a_i ≤ n - i`
(0-indexed: `a i ≤ n - 1 - i`). -/
@[enumerative_combinatorics "def_1_3_p36_inversion"]
def inversionTables (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n => range (n - i)

end Inversions

/-! ### Excedances (Section 1.4) -/

section Excedances

open Finset

variable {n : ℕ}

/-- The excedances of a permutation `w` of `[n]`: the `i` with `w(i) > i`. -/
@[enumerative_combinatorics "def_1_4_p40_excedance"]
def excedances (w : Equiv.Perm (Fin n)) : Finset (Fin n) := univ.filter fun i => i < w i

/-- The weak excedances of a permutation `w` of `[n]`: the `i` with `w(i) ≥ i`. -/
@[enumerative_combinatorics "def_1_4_p40_excedance"]
def weakExcedances (w : Equiv.Perm (Fin n)) : Finset (Fin n) := univ.filter fun i => i ≤ w i

end Excedances

/-! ### Compatible functions (Section 1.4) -/

section Compatible

open Finset

variable {n : ℕ}

/-- Definition 1.4.10: `f` is `w`-compatible if `f(w_1) ≥ f(w_2) ≥ ⋯ ≥ f(w_n)`, with
`f(w_i) > f(w_{i+1})` whenever `w_i > w_{i+1}`. -/
@[enumerative_combinatorics "def_1_4_10"]
def IsCompatible {β : Type*} [LinearOrder β] (w : Equiv.Perm (Fin n)) (f : Fin n → β) : Prop :=
  (∀ i j : Fin n, j.val = i.val + 1 → f (w j) ≤ f (w i)) ∧
    ∀ i j : Fin n, j.val = i.val + 1 → w j < w i → f (w j) < f (w i)

instance {β : Type*} [LinearOrder β] (w : Equiv.Perm (Fin n)) (f : Fin n → β) :
    Decidable (IsCompatible w f) := by
  unfold IsCompatible; infer_instance

/-- `A(w)`: the `w`-compatible functions `[n] → ℕ`. -/
@[enumerative_combinatorics "def_1_4_p45_compatible_sets"]
def compatibleSet (w : Equiv.Perm (Fin n)) : Set (Fin n → ℕ) := {f | IsCompatible w f}

/-- `A_m(w) = A(w) ∩ [m]^[n]`: the `w`-compatible functions `[n] → [m]`. -/
@[enumerative_combinatorics "def_1_4_p45_compatible_sets"]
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
@[enumerative_combinatorics "def_1_4_p42_foata"]
def foataStep (γ : List α) (a : α) : List α :=
  let p : α → Bool := fun x => if a < γ.getLastD a then decide (a < x) else decide (x < a)
  ((γ.splitBy fun x _ => !p x).map fun c => c.rotate (c.length - 1)).flatten ++ [a]

/-- The Foata map on lists: `γ_n`, obtained from the empty list by one `foataStep` per letter. -/
@[enumerative_combinatorics "def_1_4_p42_foata"]
def foataList (l : List α) : List α := l.foldl foataStep []

/-- The Foata map `ϕ` on words `w : Fin n → α` (for a permutation `w`, applied to `⇑w`). The
default letter `w i` is never used, since `foataList` preserves length. -/
@[enumerative_combinatorics "def_1_4_p42_foata"]
def foataWord (w : Fin n → α) : Fin n → α :=
  fun i => (foataList (List.ofFn w)).getD i (w i)

/-- Equation (1.44): two statistics `f, g` on a finite set have a symmetric joint distribution if
`#{x : f x = j, g x = k} = #{x : f x = k, g x = j}` for all `j, k`. -/
@[enumerative_combinatorics "def_1_4_p43_symmetric_joint"]
def HasSymmJointDistrib {S : Type*} [Fintype S] (f g : S → ℕ) : Prop :=
  ∀ j k : ℕ, #{x | f x = j ∧ g x = k} = #{x | f x = k ∧ g x = j}

/-- The inverse descent set `ID(w) = D(w⁻¹)` of a permutation. -/
@[enumerative_combinatorics "def_1_4_p43_inverse_descent"]
def invDescentSet (w : Equiv.Perm (Fin n)) : Finset ℕ := descentSet ⇑w⁻¹

/-- The inverse major index `imaj(w) = maj(w⁻¹)` of a permutation. -/
@[enumerative_combinatorics "def_1_4_p43_inverse_descent"]
def imaj (w : Equiv.Perm (Fin n)) : ℕ := maj ⇑w⁻¹

end Foata

/-! ### Pattern avoidance (Section 1.5) -/

section PatternAvoidance

open Finset

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A word `w` is `u`-avoiding, for a pattern `u ∈ S_k`, if no subsequence of `w` of length `k`
has its terms in the same relative order as `u`. -/
@[enumerative_combinatorics "def_1_5_p50_pattern_avoid"]
def Avoids (w : Fin n → α) {k : ℕ} (u : Equiv.Perm (Fin k)) : Prop :=
  ¬ ∃ f : Fin k → Fin n, (∀ a b, a < b → f a < f b) ∧ ∀ a b, (w (f a) < w (f b) ↔ u a < u b)

instance (w : Fin n → α) {k : ℕ} (u : Equiv.Perm (Fin k)) : Decidable (Avoids w u) := by
  unfold Avoids; infer_instance

/-- The sequences `λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ ≥ 0` with `λᵢ ≤ n - i` (the book's `1`-based `i`; here
`l i < n - i` for `i : Fin n`). -/
@[enumerative_combinatorics "def_1_5_p50_staircase_seqs"]
def staircaseSeqs (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n => range (n - i.val)).filter fun l => ∀ i j, i ≤ j → l j ≤ l i

end PatternAvoidance

/-! ### Binary trees and increasing trees (Section 1.5) -/

section IncreasingTrees

open Finset

variable {n : ℕ}

/-- The symmetric-order reading of a labelled binary tree: left subtree, root, right subtree. -/
@[enumerative_combinatorics "def_1_5_p51_symmetric_order"]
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
@[enumerative_combinatorics "def_1_5_p51_increasing_tree"]
def IsIncreasingBinaryTree (n : ℕ) (t : BinaryTree ℕ) : Prop :=
  (symmOrder t).Perm (List.range' 1 n) ∧ IsIncreasing t

/-- The number of vertices of a binary tree having a left successor. -/
@[enumerative_combinatorics "def_1_5_p52_num_left"]
def numWithLeft {β : Type*} : BinaryTree β → ℕ
  | .nil => 0
  | .node _ l r => (match l with | .nil => 0 | .node .. => 1) + numWithLeft l + numWithLeft r

/-- A binary tree is complete if every vertex has either no successor or two. -/
@[enumerative_combinatorics "def_1_5_p52_complete"]
def IsComplete {β : Type*} : BinaryTree β → Prop
  | .nil => True
  | .node _ l r => (l.numNodes = 0 ↔ r.numNodes = 0) ∧ IsComplete l ∧ IsComplete r

/-- The unordered increasing trees on `{0, 1, …, n}` with root `0`, as parent functions:
`p i ≤ i` is the parent of the vertex `i + 1`. The successors of `v` are the `i + 1` with
`p i = v`, and an endpoint is a vertex of `[n]` with no successor. -/
@[enumerative_combinatorics "def_1_5_p53_increasing_tree_unordered"]
def increasingTrees (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n => range (i.val + 1)

end IncreasingTrees

/-! ### The secant and tangent series (Section 1.6) -/

section SecTan

open Finset PowerSeries

/-- The formal power series `sec x = 1 / cos x` over `ℚ`. -/
@[enumerative_combinatorics "def_1_6_p54_sec_tan"]
noncomputable def secSeries : PowerSeries ℚ := (cos ℚ)⁻¹

/-- The formal power series `tan x = sin x · sec x` over `ℚ`. -/
@[enumerative_combinatorics "def_1_6_p54_tan"]
noncomputable def tanSeries : PowerSeries ℚ := sin ℚ * secSeries

end SecTan

/-! ### Flip equivalence of binary trees (Section 1.6) -/

section FlipEquivalence

open Finset

/-- The flip of a labelled binary tree at the vertex labelled `a`: its left and right subtrees are
interchanged. -/
@[enumerative_combinatorics "def_1_6_p56_flip"]
def flipAt (a : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node b l r => if b = a then .node b r l else .node b (flipAt a l) (flipAt a r)

/-- The flip-equivalence classes of increasing binary trees on `[n]`: two trees are equivalent when
a sequence of flips takes one to the other. -/
@[enumerative_combinatorics "def_1_6_p56_flip_equiv"]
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
@[enumerative_combinatorics "def_1_6_p59_char_monomial"]
noncomputable def charMonomial (n : ℕ) (S : Finset ℕ) : FreeAlgebra ℤ ABLetter :=
  ((List.range' 1 (n - 1)).map fun i =>
    FreeAlgebra.ι ℤ (if i ∈ S then ABLetter.b else ABLetter.a)).prod

/-- The substitution `c ↦ a + b`, `d ↦ ab + ba`: `Φ ↦ Φ(a + b, ab + ba)`. -/
@[enumerative_combinatorics "def_1_6_p59_cd_subst"]
noncomputable def cdSubst : FreeAlgebra ℤ CDLetter →ₐ[ℤ] FreeAlgebra ℤ ABLetter :=
  FreeAlgebra.lift ℤ fun x => match x with
    | .c => FreeAlgebra.ι ℤ ABLetter.a + FreeAlgebra.ι ℤ ABLetter.b
    | .d => FreeAlgebra.ι ℤ ABLetter.a * FreeAlgebra.ι ℤ ABLetter.b +
        FreeAlgebra.ι ℤ ABLetter.b * FreeAlgebra.ι ℤ ABLetter.a

/-- The `ab`-index (1.63) `Ψ_n = ∑_{w ∈ S_n} u_{D(w)}` of the symmetric group. -/
@[enumerative_combinatorics "def_1_6_p60_ab_index"]
noncomputable def abIndex (n : ℕ) : FreeAlgebra ℤ ABLetter :=
  ∑ w : Equiv.Perm (Fin n), charMonomial n (descentSet ⇑w)

/-- `ω(S) ⊆ [n - 2]`: the `i` such that exactly one of `i`, `i + 1` lies in `S`. -/
@[enumerative_combinatorics "def_1_6_p61_omega"]
def omega (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Icc 1 (n - 2)).filter fun i => (i ∈ S ↔ i + 1 ∉ S)

end CDIndex

/-! ### q-binomial coefficients and partition counts (Section 1.7) -/

section QBinomial

open Finset Polynomial

/-- The q-binomial coefficient `(n k)`, defined by the q-Pascal recurrence (1.67). -/
@[enumerative_combinatorics "def_1_7_p62_q_binomial"]
noncomputable def qBinom (R : Type*) [Semiring R] : ℕ → ℕ → Polynomial R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom R n (k + 1) + X ^ (n - k) * qBinom R n k

/-- `p_k(n)`: the number of partitions of `n` into exactly `k` parts. -/
@[enumerative_combinatorics "def_1_7_p65_num_partitions_parts"]
def numPartitionsParts (n k : ℕ) : ℕ :=
  (univ.filter fun l : Nat.Partition n => l.parts.card = k).card

/-- `p(j, k, n)`: the number of partitions of `n` into at most `k` parts, each at most `j`. -/
@[enumerative_combinatorics "def_1_7_p65_num_partitions_box"]
def numPartitionsBox (j k n : ℕ) : ℕ :=
  (univ.filter fun l : Nat.Partition n => l.parts.card ≤ k ∧ ∀ i ∈ l.parts, i ≤ j).card

end QBinomial

/-! ### Parts and conjugates of partitions (Sections 1.7-1.8) -/

section Partitions

open Finset Polynomial

/-- `λ_{i+1}`: the `(i+1)`-st largest part of the partition `l` (`0` if `l` has at most `i` parts),
so that `l` is the weakly decreasing sequence `(partitionPart l 0, partitionPart l 1, ...)`. -/
@[enumerative_combinatorics "def_1_7_p65_partition"]
def partitionPart {n : ℕ} (l : Nat.Partition n) (i : ℕ) : ℕ :=
  (l.parts.sort (· ≥ ·)).getD i 0

/-- `∑_{j<N} #{s_i > j} = ∑_i min(s_i, N)`. -/
theorem sum_range_card_filter_lt (N : ℕ) (s : Multiset ℕ) :
    ∑ j ∈ range N, (s.filter (j < ·)).card = (s.map (min · N)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons, Multiset.card_add, Finset.sum_add_distrib, ih,
      Multiset.map_cons, Multiset.sum_cons]
    congr 1
    simp only [apply_ite Multiset.card, Multiset.card_singleton, Multiset.card_zero]
    rw [← Finset.card_filter, show (range N).filter (· < a) = range (min a N) by
      ext j; simp [and_comm]]
    simp

/-- The parts of the conjugate partition sum to `n`. -/
theorem sum_range_card_filter_parts {n : ℕ} (l : Nat.Partition n) :
    ((Multiset.range n).map fun j => (l.parts.filter (j < ·)).card).sum = n := by
  change ∑ j ∈ range n, (l.parts.filter (j < ·)).card = n
  rw [sum_range_card_filter_lt, Multiset.map_congr rfl fun i hi =>
    min_eq_left (Nat.Partition.le_of_mem_parts hi), Multiset.map_id', l.parts_sum]

/-- The conjugate partition `λ'`, whose `j`-th part is `λ'_j = #{i : λ_i ≥ j}`: its Young diagram
is the reflection of that of `λ` in the main diagonal. -/
@[enumerative_combinatorics "def_1_8_p68_conjugate"]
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
@[enumerative_combinatorics "def_1_7_p62_q_multinomial"]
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
@[enumerative_combinatorics "def_1_9_p79_equiv_balls"]
def BallsEquiv (f g : N → X) : Prop :=
  ∃ u : Equiv.Perm N, ∀ a, f (u a) = g a

/-- `f` and `g` are equivalent with `X` indistinguishable: `v (f a) = g a` for a bijection
`v : X → X`. -/
@[enumerative_combinatorics "def_1_9_p79_equiv_boxes"]
def BoxesEquiv (f g : N → X) : Prop :=
  ∃ v : Equiv.Perm X, ∀ a, v (f a) = g a

/-- `f` and `g` are equivalent with `N` and `X` indistinguishable: `v (f (u a)) = g a` for
bijections `u : N → N` and `v : X → X`. -/
@[enumerative_combinatorics "def_1_9_p79_equiv_both"]
def BothEquiv (f g : N → X) : Prop :=
  ∃ u : Equiv.Perm N, ∃ v : Equiv.Perm X, ∀ a, v (f (u a)) = g a

end TwelvefoldWay

/-! ### Complete flags (Section 1.10) -/

section Flags

open Finset

variable (F : Type*) [Field F] [Fintype F] {n : ℕ}

/-- `F(n, q)`: the complete flags `{0} = V_0 ⊂ V_1 ⊂ ⋯ ⊂ V_n = F_q^n` with `dim V_i = i`. -/
@[enumerative_combinatorics "def_1_10_p100_flag"]
def CompleteFlag (n : ℕ) : Type _ :=
  {V : Fin (n + 1) → Submodule F (Fin n → F) // Monotone V ∧ ∀ i, Module.finrank F (V i) = i}

end Flags

/-! ### Monic irreducible polynomials and partitions (Section 1.10) -/

section MonicIrreducible

open Finset Polynomial

/-- `I(K)`: the nonconstant monic irreducible polynomials over the field `K`. -/
@[enumerative_combinatorics "def_1_10_p90_monic_irreducible"]
abbrev MonicIrreducible (K : Type*) [Field K] : Type _ := {f : K[X] // f.Monic ∧ Irreducible f}

/-- `Par`: the set of all partitions of all nonnegative integers; `λ = ⟨|λ|, λ⟩`. -/
@[enumerative_combinatorics "def_1_10_p90_par"]
abbrev Par : Type := Σ n : ℕ, n.Partition

end MonicIrreducible

/-! ### Orbit types (Section 1.10) -/

section OrbitType

open Finset Polynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- The orbit type `Φ_M : I(K) → Par` of `M ∈ Mat(n, K)`: `Φ_M(f)` has
`((r_{i-1} - r_i) - (r_i - r_{i+1})) / deg f` parts equal to `i`, where `r_i` is the rank of
`f(M)^i`. -/
@[enumerative_combinatorics "def_1_10_p90_orbit_type"]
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
@[enumerative_combinatorics "def_1_10_p91_num_orbits"]
noncomputable def numConjClasses (n : ℕ) : ℕ :=
  Nat.card (ConjClasses (Matrix (Fin n) (Fin n) F))

end ConjClasses

/-! ### The cycle indicator of matrices (Section 1.10) -/

section CycleIndicator

open Finset Polynomial

variable (F : Type*) [Field F] [Fintype F]

/-- The indeterminate `t_{f,λ}` of the cycle indicator, with the convention `t_{f,∅} = 1`. -/
@[enumerative_combinatorics "def_1_10_p92_cycle_var"]
noncomputable def cycleVar (f : MonicIrreducible F) (l : Par) :
    MvPolynomial (MonicIrreducible F × Par) ℚ :=
  if l.1 = 0 then 1 else MvPolynomial.X (f, l)

/-- The monomial `t^{Φ_M} = ∏_{f ∈ I} t_{f, Φ_M(f)}` of a matrix `M`. -/
@[enumerative_combinatorics "def_1_10_p92_cycle_monomial"]
noncomputable def cycleMonomial {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    MvPolynomial (MonicIrreducible F × Par) ℚ :=
  ∏ᶠ f : MonicIrreducible F, cycleVar F f (orbitType M f)

/-- The cycle indicator `Z_n(t; q) = (1/γ(n)) ∑_{M ∈ Mat(n, q)} t^{Φ_M}`. -/
@[enumerative_combinatorics "def_1_10_p92_cycle_indicator"]
noncomputable def matrixCycleIndicator (n : ℕ) : MvPolynomial (MonicIrreducible F × Par) ℚ :=
  (1 / (Nat.card (GL (Fin n) F) : ℚ)) • ∑ M : Matrix (Fin n) (Fin n) F, cycleMonomial F M

/-- `c_f(λ)`: the number of automorphisms of the `F_q[u]`-module
`⨁_i F_q[u]/(f(u)^{λ_i})`, i.e. of matrices commuting with a fixed matrix of orbit type
`f ↦ λ`, `g ↦ ∅` (`g ≠ f`). -/
@[enumerative_combinatorics "def_1_10_p93_centralizer_count"]
noncomputable def centralizerCount (f : MonicIrreducible F) (l : Par) : ℕ :=
  Nat.card ((Π i : Fin l.2.parts.toList.length,
      F[X] ⧸ Ideal.span {(f : F[X]) ^ l.2.parts.toList.get i}) ≃ₗ[F[X]]
    (Π i : Fin l.2.parts.toList.length,
      F[X] ⧸ Ideal.span {(f : F[X]) ^ l.2.parts.toList.get i}))

/-- `M` is diagonalizable over `K`: it is conjugate under `GL(n, K)` to a diagonal matrix. -/
@[enumerative_combinatorics "def_1_10_p94_diagonalizable"]
def IsDiagonalizable {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ d : Fin n → K, IsConj M (Matrix.diagonal d)

/-- `h_i = λ'_1 + ⋯ + λ'_i`, where `λ'_j` is the number of parts of `λ` that are `≥ j`. -/
@[enumerative_combinatorics "def_1_10_p95_conj_partial_sum"]
def conjPartialSum (parts : Multiset ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 i, (parts.filter (j ≤ ·)).card

/-- `Ẑ_n(t; q)`: the cycle indicator with `t_{f,λ}` specialized to `t_f^{|λ|}`. -/
@[enumerative_combinatorics "def_1_10_p98_zhat"]
noncomputable def matrixCycleIndicatorHat (n : ℕ) : MvPolynomial (MonicIrreducible F) ℚ :=
  MvPolynomial.aeval (fun p : MonicIrreducible F × Par => MvPolynomial.X p.1 ^ p.2.1)
    (matrixCycleIndicator F n)

/-- `β*(n, q)`: the number of monic irreducible polynomials `f ≠ z` of degree `n` over `F_q`. -/
@[enumerative_combinatorics "def_1_10_p99_irreducible_count_nonz"]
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
@[enumerative_combinatorics "def_2_1_p224_f_exact"]
def weightExact (P : A → Finset S) (w : A → G) (T : Finset S) : G :=
  ∑ x with P x = T, w x

/-- `f_≥(T)`: the `w`-weighted number of objects having at least the properties in `T`. -/
@[enumerative_combinatorics "def_2_1_p224_f_at_least"]
def weightAtLeast (P : A → Finset S) (w : A → G) (T : Finset S) : G :=
  ∑ x with T ⊆ P x, w x

/-- `f_≤(T)`: the `w`-weighted number of objects having at most the properties in `T`. -/
@[enumerative_combinatorics "def_2_1_p225_f_at_most"]
def weightAtMost (P : A → Finset S) (w : A → G) (T : Finset S) : G :=
  ∑ x with P x ⊆ T, w x

end Sieve

/-! ### The maps `φ`, `ψ` of Theorem 2.1.1 (Section 2.1) -/

section SubsetSums

open Finset

variable {S K : Type*} [Fintype S] [DecidableEq S]

/-- `φ f (T) = ∑_{Y ⊇ T} f(Y)` (equation (2.1)). -/
@[enumerative_combinatorics "def_2_1_p223_superset_sum"]
def supersetSum [AddCommMonoid K] (f : Finset S → K) (T : Finset S) : K :=
  ∑ Y with T ⊆ Y, f Y

/-- `ψ f (T) = ∑_{Y ⊇ T} (-1)^{#(Y - T)} f(Y)` (proof of Theorem 2.1.1). -/
@[enumerative_combinatorics "def_2_1_p224_superset_alt_sum"]
def supersetAltSum [AddCommGroup K] (f : Finset S → K) (T : Finset S) : K :=
  ∑ Y with T ⊆ Y, (-1 : ℤ) ^ #(Y \ T) • f Y

end SubsetSums

/-! ### The index sequence of Proposition 2.2.6 (Section 2.2) -/

section Boundary

/-- For properties `P_1, …, P_n` (indexed by `Fin n`, the index `i` standing for `P_{i+1}`) and
`T = {P_{s_1}, …, P_{s_k}}` with `1 ≤ s_1 < ⋯ < s_k ≤ n`, the sequence
`s_0 = 0, s_1, …, s_k, s_{k+1} = n`: `boundarySeq T i = s_i` for `0 ≤ i ≤ k + 1`. -/
@[enumerative_combinatorics "def_2_2_p230_boundary_seq"]
def boundarySeq {n : ℕ} (T : Finset (Fin n)) (i : ℕ) : ℕ :=
  ((0 :: (T.sort (· ≤ ·)).map fun s : Fin n => s.val + 1) ++ [n]).getD i 0

end Boundary

/-! ### Rook numbers, hit numbers and Ferrers boards (Sections 2.3-2.4) -/

section Rooks

open Finset Polynomial

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A set of squares is nonattacking if no two of its squares share a coordinate. -/
@[enumerative_combinatorics "def_2_3_p231_rook_number"]
def IsNonattacking (C : Finset (α × β)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

instance (C : Finset (α × β)) : Decidable (IsNonattacking C) := by
  unfold IsNonattacking; infer_instance

/-- The rook number `r_k(B)`: the number of ways to place `k` nonattacking rooks on `B`. -/
@[enumerative_combinatorics "def_2_3_p231_rook_number"]
def rookNumber (B : Finset (α × β)) (k : ℕ) : ℕ :=
  #{C ∈ B.powersetCard k | IsNonattacking C}

/-- The rook polynomial `r_B(x) = ∑_k r_k(B) x^k`. -/
@[enumerative_combinatorics "def_2_3_p231_rook_polynomial"]
noncomputable def rookPolynomial (B : Finset (α × β)) : ℤ[X] :=
  ∑ k ∈ range (B.card + 1), C (rookNumber B k : ℤ) * X ^ k

/-- The hit number `N_j(B)`: the number of `w ∈ S_n` whose graph `{(i, w i)}` meets `B` in exactly
`j` squares. -/
@[enumerative_combinatorics "def_2_3_p231_hit_number"]
def hitNumber {n : ℕ} (B : Finset (Fin n × Fin n)) (j : ℕ) : ℕ :=
  #{w : Equiv.Perm (Fin n) | #{p ∈ B | w p.1 = p.2} = j}

/-- The hit polynomial `N_n(x) = ∑_j N_j(B) x^j`. -/
@[enumerative_combinatorics "def_2_3_p231_hit_polynomial"]
noncomputable def hitPolynomial {n : ℕ} (B : Finset (Fin n × Fin n)) : ℤ[X] :=
  ∑ j ∈ range (n + 1), C (hitNumber B j : ℤ) * X ^ j

/-- The Ferrers board of shape `(b_1, …, b_m)`: the squares `(i, j)` with `1 ≤ i ≤ m` and
`1 ≤ j ≤ b_i` (column `i`, row `j`, cartesian coordinates). The shape is meant nondecreasing. -/
@[enumerative_combinatorics "def_2_4_p235_ferrers_board"]
def ferrersBoard (b : List ℕ) : Finset (ℕ × ℕ) :=
  (range b.length).biUnion fun i => (Icc 1 (b.getD i 0)).image fun j => (i + 1, j)

end Rooks

section Menage

open Finset Polynomial

/-- The ménage board `{(i, i), (i, i + 1 mod n) : i ∈ [n]}` of Example 2.3.3, 0-indexed. -/
@[enumerative_combinatorics "def_2_3_p233_menage_board"]
def menageBoard (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.image (fun i => (i, i)) ∪ univ.image (fun i => (i, finRotate n i))

/-- The `k`-subsets of `m` points `0, 1, …, m - 1` arranged in a circle with no two consecutive
points (`i` and `i + 1 mod m`) both chosen. -/
@[enumerative_combinatorics "def_2_3_p233_circular_nonconsecutive"]
def circularNonconsecutive (m k : ℕ) : Finset (Finset (Fin m)) :=
  {S ∈ (univ : Finset (Fin m)).powersetCard k | ∀ i ∈ S, finRotate m i ∉ S}

open Classical in
/-- `f(c_1, …, c_m)` of Theorem 2.4.4: the number of Ferrers boards with no empty columns having
the same rook polynomial as the Ferrers board of shape `c`. A Ferrers board with no empty columns
is a partition of its number of squares, read with its columns in increasing order; since `r_1` is
the number of squares, only partitions of `c.sum` can qualify. -/
@[enumerative_combinatorics "def_2_4_p236_num_same_rook"]
noncomputable def numSameRook (c : List ℕ) : ℕ :=
  #{p : Nat.Partition c.sum |
    rookPolynomial (ferrersBoard (p.parts.sort (· ≤ ·))) = rookPolynomial (ferrersBoard c)}

end Menage

/-! ### Unimodal sequences and V-partitions (Section 2.5) -/

section Unimodal

open Finset

/-- A list `d₁ ⋯ d_m` is unimodal if `d₁ ≤ ⋯ ≤ d_j ≥ d_{j+1} ≥ ⋯ ≥ d_m` for some `j ∈ [m]`; here
`j + 1` is the book's `j`. The empty list is not unimodal. -/
@[enumerative_combinatorics "def_2_5_p238_unimodal"]
def IsUnimodal (l : List ℕ) : Prop :=
  ∃ j < l.length, (l.take (j + 1)).Pairwise (· ≤ ·) ∧ (l.drop j).Pairwise (· ≥ ·)

instance (l : List ℕ) : Decidable (IsUnimodal l) := by
  unfold IsUnimodal; infer_instance

/-- `u(n)`: the number of unimodal sequences of weight `n`, i.e. of compositions of `n` whose
sequence of parts is unimodal. In particular `u(0) = 0`. -/
@[enumerative_combinatorics "def_2_5_p238_num_unimodal"]
def numUnimodal (n : ℕ) : ℕ :=
  #{α : Composition n | IsUnimodal α.blocks}

/-- `D_n`: the double partitions of `n`, i.e. the pairs `(a, b)` of partitions with
`∑ aᵢ + ∑ bᵢ = n`, each recorded by its multiset of nonzero parts. -/
@[enumerative_combinatorics "def_2_5_p239_double_partition"]
def doublePartitions (n : ℕ) : Finset (Multiset ℕ × Multiset ℕ) :=
  (antidiagonal n).biUnion fun p =>
    ((univ : Finset (Nat.Partition p.1)) ×ˢ (univ : Finset (Nat.Partition p.2))).image
      fun q => (q.1.parts, q.2.parts)

/-- `V_n`: the V-partitions of `n`, i.e. the arrays (2.27) with root `c`, top row
`c ≥ a₁ ≥ a₂ ≥ ⋯`, bottom row `c ≥ b₁ ≥ b₂ ≥ ⋯` and `c + ∑ aᵢ + ∑ bᵢ = n`, recorded as
`(c, a, b)` with `a`, `b` the multisets of nonzero terms of the two rows. -/
@[enumerative_combinatorics "def_2_5_p238_v_partition"]
def vPartitions (n : ℕ) : Finset (ℕ × Multiset ℕ × Multiset ℕ) :=
  (range (n + 1)).biUnion fun c =>
    ((doublePartitions (n - c)).filter fun ab => (∀ x ∈ ab.1, x ≤ c) ∧ ∀ x ∈ ab.2, x ≤ c).image
      fun ab => (c, ab)

/-- `v(n) = #V_n`: the number of V-partitions of `n`. In particular `v(0) = 1`. -/
@[enumerative_combinatorics "def_2_5_p239_num_v_partitions"]
def numVPartitions (n : ℕ) : ℕ :=
  #(vPartitions n)

end Unimodal

/-! ### Sign-reversing involutions (Section 2.6) -/

/-- `τ` is a sign-reversing involution of `X = X⁺ ⊔ X⁻`, where `X⁺ = {x ∈ X | pos x}`: it maps
`X` to itself, is an involution there, sends each non-fixed point to a point of the opposite sign
(condition (a) of p. 243), and fixes only positive points (condition (b)). -/
@[enumerative_combinatorics "def_2_6_p243_sign_reversing"]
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
@[enumerative_combinatorics "def_2_6_p243_involution_principle"]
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
@[enumerative_combinatorics "def_2_6_p244_sieve_step"]
noncomputable def sieveStep (x : ι) : ι :=
  if hx : f x ∈ Y' then (g.symm ⟨f x, hx⟩ : ι) else x

open Classical in
/-- The sieve-equivalence map `h` of (2.33): `h x = f ((g⁻¹ f)ⁿ x)` for the least `n ≥ 0` with this
point outside `Y'` (and `f x` if there is none, which does not happen outside `Y`). -/
@[enumerative_combinatorics "def_2_6_p244_sieve_equivalence"]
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
@[enumerative_combinatorics "def_2_7_p246_lattice_path"]
def IsRightDownPath (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) : Prop :=
  IsLatticePath ({![1, 0], ![0, -1]} : Set (Fin 2 → ℤ)) p.2 ∧ ∀ r c, 0 ≤ p.2 r c

/-- The weight `Λ(L)` of a lattice path: the product, over its horizontal steps
`(i, j) → (i + 1, j)`, of the indeterminate `x_j`. -/
@[enumerative_combinatorics "def_2_7_p246_weight"]
noncomputable def pathWeight (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) : MvPolynomial ℕ ℤ :=
  ∏ r : Fin p.1 with p.2 r.succ - p.2 r.castSucc = ![1, 0],
    MvPolynomial.X (p.2 r.castSucc 1).toNat

/-- The weight `Λ(L)` of an `n`-path `L = (L₁, …, L_n)`: the product of the weights of its
paths. -/
@[enumerative_combinatorics "def_2_7_p246_npath_weight"]
noncomputable def nPathWeight {n : ℕ} (L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :
    MvPolynomial ℕ ℤ :=
  ∏ i, pathWeight (L i)

/-- The set `A(α, β, γ, δ)` of `n`-paths of type `(α, β, γ, δ)`: `L_i` is a lattice path in `ℕ²`
with steps `(1, 0)`, `(0, -1)` from `(β_i, γ_i)` to `(α_i, δ_i)`. -/
@[enumerative_combinatorics "def_2_7_p246_A"]
def nPathsOfType {n : ℕ} (α β γ δ : Fin n → ℕ) :
    Set (Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :=
  {L | ∀ i, IsRightDownPath (L i) ∧ (L i).2 0 = ![(β i : ℤ), γ i] ∧
    (L i).2 (Fin.last (L i).1) = ![(α i : ℤ), δ i]}

/-- The polynomial `h(m; γ, δ) = ∑ x_{k₁} x_{k₂} ⋯ x_{k_m}`, summed over the integer sequences
`γ ≥ k₁ ≥ k₂ ≥ ⋯ ≥ k_m ≥ δ`; it is `0` when `m < 0`, and for `m = 0` it is `1` if `γ ≥ δ` and
`0` otherwise. -/
@[enumerative_combinatorics "def_2_7_p246_h"]
noncomputable def chainSum (m : ℤ) (γ δ : ℕ) : MvPolynomial ℕ ℤ :=
  if m < 0 then 0 else
    ∑ k : Fin m.toNat → Fin (γ + 1) with
        (∀ a b, a ≤ b → k b ≤ k a) ∧ (∀ a, δ ≤ (k a : ℕ)) ∧ δ ≤ γ,
      ∏ a, MvPolynomial.X (k a : ℕ)

/-- An `n`-path is intersecting if two of its paths, `L_i` and `L_j` with `i ≠ j`, have a point
in common. -/
@[enumerative_combinatorics "def_2_7_p246_intersecting"]
def IsIntersecting {n : ℕ} (L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ s t, (L i).2 s = (L j).2 t

/-- The set `B(α, β, γ, δ)` of nonintersecting `n`-paths of type `(α, β, γ, δ)`. -/
@[enumerative_combinatorics "def_2_7_p247_B"]
def nonintersectingNPaths {n : ℕ} (α β γ δ : Fin n → ℕ) :
    Set (Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :=
  {L | L ∈ nPathsOfType α β γ δ ∧ ¬ IsIntersecting L}

/-- The weight sum `B(α, β, γ, δ) = ∑_{L ∈ B(α, β, γ, δ)} Λ(L)`. -/
@[enumerative_combinatorics "def_2_7_p247_B_weight"]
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
@[enumerative_combinatorics "def_3_1_p280_saturated"]
def IsSaturatedChain (C : Set α) : Prop :=
  IsChain (· ≤ ·) C ∧
    ∀ u ∉ C, ∀ s ∈ C, ∀ t ∈ C, s < u → u < t → ¬ IsChain (· ≤ ·) (insert u C)

/-- `P` is graded of rank `n`: every maximal chain has `n + 1` elements (p. 281). -/
@[enumerative_combinatorics "def_3_1_p281_graded"]
def IsGradedOfRank (α : Type*) [PartialOrder α] (n : ℕ) : Prop :=
  ∀ C : Set α, IsMaxChain (· ≤ ·) C → C.encard = n + 1

/-- `P` (possibly infinite) is graded: every element has finite height and covers raise the
height by one (p. 281). -/
@[enumerative_combinatorics "def_3_1_p281_graded_infinite"]
def IsGraded (α : Type*) [PartialOrder α] : Prop :=
  (∀ s : α, height s ≠ ⊤) ∧ ∀ s t : α, s ⋖ t → height t = height s + 1

/-- The rank `ρ(s)` of an element, its height (p. 281). -/
@[enumerative_combinatorics "def_3_1_p281_rank"]
noncomputable def posetRank (s : α) : ℕ := (height s).toNat

/-- The length `ℓ(P)` of a finite poset, `0` for the empty poset (p. 281). -/
@[enumerative_combinatorics "def_3_1_p281_length"]
noncomputable def posetLength (α : Type*) [PartialOrder α] : ℕ :=
  ((krullDim α).unbotD 0).toNat

/-- `ℓ(s,t)`, the length of the interval `[s,t]` (p. 281). -/
@[enumerative_combinatorics "def_3_1_p281_interval_length"]
noncomputable def intervalLength (s t : α) : ℕ := posetLength (Set.Icc s t)

/-- The rank-generating function `F(P,x) = ∑_{s ∈ P} x^{ρ(s)}` of a finite poset (p. 281). -/
@[enumerative_combinatorics "def_3_1_p281_rank_gen_fun"]
noncomputable def rankGenFun (R : Type*) [Semiring R] (α : Type*) [PartialOrder α] [Fintype α] :
    R[X] :=
  ∑ s : α, X ^ posetRank s

/-- The rank-generating series `F(P,q) = ∑ᵢ pᵢ qⁱ`, `pᵢ` the number of elements of rank `i`
(p. 282). -/
@[enumerative_combinatorics "def_3_1_p282_rank_gen_series"]
noncomputable def rankGenSeries (R : Type*) [Semiring R] (α : Type*) [PartialOrder α] :
    PowerSeries R :=
  PowerSeries.mk fun i => (Nat.card {s : α // posetRank s = i} : R)

/-- The number of maximal chains of `P`. -/
@[enumerative_combinatorics "def_3_1_p280_num_max_chains"]
noncomputable def numMaxChains (α : Type*) [PartialOrder α] : ℕ :=
  Nat.card {C : Set α // IsMaxChain (· ≤ ·) C}

/-- The number of multichains `s = s₀ ≤ s₁ ≤ ⋯ ≤ s_k = u` of length `k` from `s` to `u`
(p. 282). -/
@[enumerative_combinatorics "def_3_1_p282_multichain"]
noncomputable def multichainCount (s u : α) (k : ℕ) : ℕ :=
  Nat.card {f : Fin (k + 1) → α // Monotone f ∧ f 0 = s ∧ f (Fin.last k) = u}

/-- The number of chains `s = s₀ < s₁ < ⋯ < s_k = u` of length `k` from `s` to `u`. -/
@[enumerative_combinatorics "def_3_1_p280_chain_count"]
noncomputable def chainCount (s u : α) (k : ℕ) : ℕ :=
  Nat.card {f : Fin (k + 1) → α // StrictMono f ∧ f 0 = s ∧ f (Fin.last k) = u}

end Chains

/-- `P̂`, the poset `P` with a new `0̂` and `1̂` adjoined (p. 280). A type synonym of
`WithBot (WithTop α)`, so that its interval structure is the one given below. -/
@[enumerative_combinatorics "def_3_1_p280_hat"]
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
@[enumerative_combinatorics "def_3_3_p287_relatively_complemented"]
def IsRelativelyComplemented (α : Type*) [Lattice α] : Prop :=
  ∀ a b : α, a ≤ b → ∀ x, a ≤ x → x ≤ b → ∃ y, a ≤ y ∧ y ≤ b ∧ x ⊓ y = a ∧ x ⊔ y = b

/-- A finite geometric lattice: (weakly upper) semimodular and atomistic, every element a join
of atoms (p. 288). -/
@[enumerative_combinatorics "def_3_3_p288_geometric"]
class IsGeometricLattice (α : Type*) [Lattice α] [OrderBot α] : Prop
    extends IsWeakUpperModularLattice α, IsAtomistic α

/-- A poset is geometric when some lattice structure with the same order is a geometric
lattice (p. 288). -/
def IsGeometricPoset (α : Type*) [PartialOrder α] : Prop :=
  ∃ (L : Lattice α) (B : @OrderBot α (@Preorder.toLE α (@PartialOrder.toPreorder α
      L.toPartialOrder))), L.toPartialOrder = ‹PartialOrder α› ∧ @IsGeometricLattice α L B

variable (α : Type*) [PartialOrder α]

/-- `J_f(P)`, the finite order ideals of `P`, a sublattice of `J(P)` (p. 291). -/
@[enumerative_combinatorics "def_3_4_p291_Jf"]
def finiteLowerSets : Sublattice (LowerSet α) where
  carrier := {I | (I : Set α).Finite}
  supClosed' := fun I hI J hJ => by simpa [LowerSet.coe_sup] using hI.union hJ
  infClosed' := fun I hI _ _ => by simpa [LowerSet.coe_inf] using hI.subset Set.inter_subset_left

variable [Fintype α] [DecidableEq α] [DecidableLE α]

/-- The linear extensions `σ : P → [p]` of `P`, with labels `0, …, p - 1` (p. 295). -/
@[enumerative_combinatorics "def_3_5_p295_linear_extension"]
def linearExtensions : Finset (α ≃ Fin (Fintype.card α)) :=
  univ.filter fun σ => Monotone σ

/-- `e(P)`, the number of linear extensions of `P` (p. 295). -/
@[enumerative_combinatorics "def_3_5_p295_e"]
def numLinearExtensions : ℕ := #(linearExtensions α)

/-- The number of order-preserving maps from `P` to the chain `m = {1 < ⋯ < m}` (p. 295). -/
@[enumerative_combinatorics "def_3_5_p295_order_preserving_count"]
def numOrderPreservingMaps (m : ℕ) : ℕ := #{f : α → Fin m | Monotone f}

/-- The number of surjective order-preserving maps from `P` to the chain `m` (p. 295). -/
@[enumerative_combinatorics "def_3_5_p295_surj_count"]
def numSurjOrderPreservingMaps (m : ℕ) : ℕ :=
  #{f : α → Fin m | Monotone f ∧ Function.Surjective f}

end Lattices

/-! ### Order complexes and Eulerian posets (Sections 3.6-3.8) -/

section Eulerian

/-- The reduced Euler characteristic `χ̃(Δ) = ∑_{F ∈ Δ} (-1)^{dim F}`, where `dim F = #F - 1`
and the empty face is counted (p. 308). -/
@[enumerative_combinatorics "def_3_8_p308_reduced_euler_char"]
def reducedEulerChar {V : Type*} (Δ : Finset (Finset V)) : ℤ := ∑ F ∈ Δ, (-1) ^ (#F + 1)

/-- The order complex `Δ(P)`: the chains of `P`, the empty chain included (p. 308). -/
@[enumerative_combinatorics "def_3_8_p308_order_complex"]
def orderComplex (α : Type*) [PartialOrder α] [Fintype α] [DecidableLE α] : Finset (Finset α) :=
  univ.filter fun C => ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

variable (α : Type*) [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- The Möbius function of `P` alternates in sign: `(-1)^{ℓ(s,t)} μ(s,t) ≥ 0` for `s ≤ t`
(p. 311). -/
@[enumerative_combinatorics "def_3_8_p311_alternates"]
def MobiusAlternates : Prop :=
  ∀ s t : α, s ≤ t → 0 ≤ (-1) ^ intervalLength s t * mu ℤ s t

/-- An Eulerian poset: a finite graded poset with `0̂` and `1̂` whose Möbius function is
`μ(s,t) = (-1)^{ℓ(s,t)}` (p. 310). -/
@[enumerative_combinatorics "def_3_8_p310_eulerian"]
def IsEulerian [Fintype α] [BoundedOrder α] : Prop :=
  (∃ n, IsGradedOfRank α n) ∧ ∀ s t : α, s ≤ t → mu ℤ s t = (-1) ^ intervalLength s t

end Eulerian

/-! ### Zeta polynomials and flag vectors (Sections 3.12-3.14) -/

section Flags

variable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

/-- The number of multichains `t₁ ≤ ⋯ ≤ t_k` in `P` (the book's `Z(P, k+1)`, p. 333). -/
@[enumerative_combinatorics "def_3_12_p333_multichain_count"]
def numMultichains (k : ℕ) : ℕ := #{f : Fin k → α | Monotone f}

/-- The zeta polynomial, by (3.51): `Z(P,n) = ∑_{i ≥ 2} b_i (n-2 choose i-2)`, where `b_i` is
the number of chains `t₁ < ⋯ < t_{i-1}` of `P` (p. 333). -/
@[enumerative_combinatorics "def_3_12_p333_zeta_polynomial"]
noncomputable def zetaPolynomial : ℚ[X] :=
  ∑ i ∈ range (Fintype.card α + 1),
    C ((chainCount (⊥ : Hat α) ⊤ (i + 2) : ℚ) / i.factorial) * (descPochhammer ℚ i).comp (X - 2)

/-- The order polynomial `Ω_P`, whose value at `m` is the number of order-preserving maps
`P → m` (p. 334). -/
@[enumerative_combinatorics "def_3_12_p334_order_polynomial"]
noncomputable def orderPolynomial : ℚ[X] :=
  ∑ s ∈ range (Fintype.card α + 1),
    C ((numSurjOrderPreservingMaps α s : ℚ) / s.factorial) * descPochhammer ℚ s

/-- The rank-selected subposet `P_S = {t : ρ(t) ∈ S}` (p. 335). -/
@[enumerative_combinatorics "def_3_13_p335_rank_selected"]
noncomputable def rankSelected (S : Finset ℕ) : Finset α := by
  classical exact univ.filter fun t => posetRank t ∈ S

/-- The flag `f`-vector `α_P(S)`, the number of maximal chains of `P_S` (p. 335). -/
@[enumerative_combinatorics "def_3_13_p335_flag_f"]
noncomputable def flagF (S : Finset ℕ) : ℕ := numMaxChains (rankSelected α S)

/-- The flag `h`-vector, (3.52): `β_P(S) = ∑_{T ⊆ S} (-1)^{#(S-T)} α_P(T)` (p. 335). -/
@[enumerative_combinatorics "def_3_13_p335_flag_h"]
noncomputable def flagH (S : Finset ℕ) : ℤ :=
  ∑ T ∈ S.powerset, (-1) ^ #(S \ T) * (flagF α T : ℤ)

variable {α} in
/-- The Jordan–Hölder set `L(P,ω) = {ω ∘ σ⁻¹ : σ a linear extension}` of a labeling
`ω : P ≃ [p]` (labels `0, …, p - 1`): `w ∈ L(P,ω)` iff `t ↦ w⁻¹(ω t)` is order-preserving
(p. 336). -/
@[enumerative_combinatorics "def_3_13_p336_jordan_holder"]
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
@[enumerative_combinatorics "def_3_3_p285_lattice"]
def IsLatticePoset (α : Type*) [PartialOrder α] : Prop :=
  ∀ s t : α, (∃ u, IsLUB {s, t} u) ∧ ∃ u, IsGLB {s, t} u

/-- A *meet-semilattice* (p. 286), as a property of a poset: every pair of elements has a greatest
lower bound. -/
@[enumerative_combinatorics "def_3_3_p286_semilattice"]
def IsMeetSemilatticePoset (α : Type*) [PartialOrder α] : Prop :=
  ∀ s t : α, ∃ u, IsGLB {s, t} u

/-- A *join-semilattice* (p. 286), as a property of a poset: every pair of elements has a least
upper bound. -/
@[enumerative_combinatorics "def_3_3_p286_join_semilattice"]
def IsJoinSemilatticePoset (α : Type*) [PartialOrder α] : Prop :=
  ∀ s t : α, ∃ u, IsLUB {s, t} u

end Poset

end PosetLattice

/-! ### The lattice of flats of a finite set of vectors (Section 3.3) -/

section PosetFlats

variable (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The lattice `L(S)` (p. 288) of a finite subset `S` of a vector space `V` over `K`: the
subsets of `S` of the form `S ∩ W` with `W` a linear subspace of `V`, ordered by inclusion. -/
@[enumerative_combinatorics "def_3_3_p288_flats"]
def Flats (S : Finset V) : Type _ :=
  {T : Finset V // ∃ W : Submodule K V, (T : Set V) = (S : Set V) ∩ (W : Set V)}

namespace Flats

variable {K} {S : Finset V}

instance : CoeOut (Flats K S) (Finset V) := ⟨Subtype.val⟩

instance : PartialOrder (Flats K S) := Subtype.partialOrder _

/-- A flat of `S` is a subset of `S`. -/
theorem subset_ground (T : Flats K S) : (T : Finset V) ⊆ S := by
  obtain ⟨W, hW⟩ := T.2
  intro x hx
  have : x ∈ (T : Set V) := hx
  rw [hW] at this
  exact this.1

/-- A subset `T ⊆ S` is a flat iff it contains every element of `S` in its span. -/
theorem exists_eq_inter_iff (T : Finset V) :
    (∃ W : Submodule K V, (T : Set V) = (S : Set V) ∩ (W : Set V)) ↔
      (T : Set V) ⊆ S ∧ (S : Set V) ∩ (Submodule.span K (T : Set V) : Set V) ⊆ T := by
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨hW ▸ Set.inter_subset_left, fun x ⟨hxS, hxT⟩ => ?_⟩
    rw [hW]
    refine ⟨hxS, ?_⟩
    have : Submodule.span K (T : Set V) ≤ W :=
      Submodule.span_le.2 (hW ▸ Set.inter_subset_right)
    exact this hxT
  · rintro ⟨h₁, h₂⟩
    refine ⟨Submodule.span K (T : Set V), Set.Subset.antisymm ?_ h₂⟩
    exact fun x hx => ⟨h₁ hx, Submodule.subset_span hx⟩

open Classical in
/-- The closure `S ∩ span A` of a set `A` of vectors, as a flat. -/
noncomputable def closure (S : Finset V) (A : Set V) : Flats K S :=
  ⟨S.filter (· ∈ Submodule.span K A), Submodule.span K A, by ext; simp⟩

/-- A vector lies in the closure of `A` exactly when it lies in `S` and in the span of `A`. -/
@[simp]
theorem mem_closure {A : Set V} {x : V} :
    x ∈ (closure (K := K) S A : Finset V) ↔ x ∈ S ∧ x ∈ Submodule.span K A := by
  classical
  simp [closure]

/-- The closure of `A` lies below every flat that contains `A`. -/
theorem closure_le {A : Set V} {T : Flats K S} (h : A ⊆ (T : Finset V)) : closure S A ≤ T := by
  intro x hx
  rw [mem_closure] at hx
  exact ((exists_eq_inter_iff (T : Finset V)).1 T.2).2
    ⟨hx.1, Submodule.span_mono h hx.2⟩

/-- A subset `A` of `S` is contained in its closure. -/
theorem subset_closure {A : Set V} (hA : A ⊆ S) : A ⊆ (closure (K := K) S A : Finset V) :=
  fun _ hx => mem_closure.2 ⟨hA hx, Submodule.subset_span hx⟩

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
@[enumerative_combinatorics "def_3_6_p301_total_chain_count"]
noncomputable def totalChainCount {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    (s u : α) : ℕ :=
  ∑ k ∈ range #(Icc s u), chainCount s u k

end PosetChains

/-! ### The Möbius algebra (Section 3.9) -/

section IncidenceAlgebraMoebiusAlgebra

open Finset Polynomial IncidenceAlgebra

/-- A type synonym for `L` carrying the commutative monoid `(L, ⊓, ⊤)`. -/
@[enumerative_combinatorics "def_3_9_p314_meet_monoid"]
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
@[enumerative_combinatorics "def_3_9_1"]
abbrev MoebiusAlgebra (L K : Type*) [Lattice L] [OrderTop L] [CommRing K] : Type _ :=
  MonoidAlgebra K (MeetMonoid L)

variable {L : Type*} [Lattice L] [BoundedOrder L] (K : Type*) [CommRing K]

/-- The basis element `t` of `A(L, K)`. -/
noncomputable def moebiusOf (t : L) : MoebiusAlgebra L K :=
  MonoidAlgebra.single (toMeet t) 1

variable [Fintype L] [DecidableEq L] [DecidableLE L] [LocallyFiniteOrder L]

/-- The element `δ_t = ∑_{s ≤ t} μ(s, t) s` of the Möbius algebra. -/
@[enumerative_combinatorics "def_3_9_p314_delta"]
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
@[enumerative_combinatorics "def_3_11_p321_arrangement"]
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
@[enumerative_combinatorics "def_3_11_p321_dim"]
noncomputable def dim : ℕ := finrank K A.ambient.direction

/-- The intersection `⋂_{H ∈ B} H` (inside the ambient flat) of a set `B` of hyperplanes; the
empty intersection is the ambient flat. -/
def meet (B : Finset (AffineSubspace K V)) : AffineSubspace K V := A.ambient ⊓ B.inf id

/-- A set `B` of hyperplanes is **central** (p. 322) if `⋂_{H ∈ B} H ≠ ∅`. -/
@[enumerative_combinatorics "def_3_11_p322_central_subset"]
def IsCentralSubset (B : Finset (AffineSubspace K V)) : Prop := (A.meet B : Set V).Nonempty

/-- An arrangement is **central** (p. 322) if `⋂_{H ∈ A} H ≠ ∅`. -/
@[enumerative_combinatorics "def_3_11_p322_central"]
def IsCentral : Prop := A.IsCentralSubset A.hyperplanes

/-- The flats of `A`: all nonempty intersections of hyperplanes of `A`, the ambient flat (the
empty intersection) included. -/
noncomputable def flats : Finset (AffineSubspace K V) := by
  classical exact (A.hyperplanes.powerset.filter A.IsCentralSubset).image A.meet

/-- The **intersection poset** `L(A)` (p. 322): the flats of `A` ordered by reverse inclusion. -/
@[enumerative_combinatorics "def_3_11_p322_intersection_poset"]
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
theorem ambient_mem_flats : A.ambient ∈ A.flats := by
  classical
  refine Finset.mem_image.2 ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_⟩, ?_⟩
  · simpa [IsCentralSubset, meet] using A.nonempty_ambient
  · simp [meet]

/-- The bottom element `0̂ = V` of `L(A)`. -/
def bot : A.L := ⟨OrderDual.toDual A.ambient, A.ambient_mem_flats⟩

/-- The dimension of a flat of `A`. -/
noncomputable def flatDim (t : A.L) : ℕ := finrank K (OrderDual.ofDual t.1).direction

/-- The **characteristic polynomial** `χ_A(x) = ∑_{t ∈ L(A)} μ(0̂, t) x^{dim t}` (p. 322). -/
@[enumerative_combinatorics "def_3_11_p322_char_poly"]
noncomputable def charPoly : ℤ[X] :=
  ∑ t : A.L, C (IncidenceAlgebra.mu ℤ A.bot t) * X ^ A.flatDim t

/-- The lineality space of `A`: the common direction of the ambient flat and of all hyperplanes
(the orthogonal complement, for `ambient = ⊤` in an inner product space, of the span of the
normals). -/
def lineality : Submodule K V := A.ambient.direction ⊓ A.hyperplanes.inf (·.direction)

/-- The **rank** `rank(A)` (p. 321): the dimension of the span of the normals, that is
`dim(A)` minus the dimension of the lineality space. -/
@[enumerative_combinatorics "def_3_11_p321_rank"]
noncomputable def rank : ℕ := A.dim - finrank K A.lineality

/-- The **rank** `rank(B)` of a set `B` of hyperplanes of `A` (p. 323): the rank of the
subarrangement `B`. -/
@[enumerative_combinatorics "def_3_11_p323_rank_subset"]
noncomputable def rankOf (B : Finset (AffineSubspace K V)) : ℕ :=
  A.dim - finrank K (A.ambient.direction ⊓ B.inf (·.direction) : Submodule K V)

/-- The **subarrangement** of `A` formed by a subset `B ⊆ A` (p. 324). -/
@[enumerative_combinatorics "def_3_11_p324_subarrangement"]
def sub (B : Finset (AffineSubspace K V)) (hB : B ⊆ A.hyperplanes) : Arrangement K V where
  ambient := A.ambient
  hyperplanes := B
  nonempty_ambient := A.nonempty_ambient
  le_ambient H hH := A.le_ambient H (hB hH)
  nonempty_hyp H hH := A.nonempty_hyp H (hB hH)
  finrank_hyp H hH := A.finrank_hyp H (hB hH)

/-- The **deletion** `A' = A − {H₀}` of the triple `(A, A', A'')` with distinguished hyperplane
`H₀` (p. 324). -/
@[enumerative_combinatorics "def_3_11_p324_triple"]
noncomputable def deletion (H₀ : AffineSubspace K V) : Arrangement K V := by
  classical exact A.sub (A.hyperplanes.erase H₀) (Finset.erase_subset _ _)

/-- Intersecting a hyperplane `H` of the ambient flat `s` with a flat `t ≤ s` not contained in
`H`, and meeting it, drops the dimension by one. -/
theorem finrank_direction_inf_add_one [FiniteDimensional K V] {s t H : AffineSubspace K V}
    (hts : t ≤ s) (hHs : H ≤ s) (hH : finrank K H.direction + 1 = finrank K s.direction)
    (htH : ¬ t ≤ H) (hne : ((t ⊓ H : AffineSubspace K V) : Set V).Nonempty) :
    finrank K (t ⊓ H).direction + 1 = finrank K t.direction := by
  obtain ⟨p, hp⟩ := hne
  have hpt : p ∈ t := (AffineSubspace.mem_inf_iff p t H).1 hp |>.1
  have hpH : p ∈ H := (AffineSubspace.mem_inf_iff p t H).1 hp |>.2
  rw [AffineSubspace.direction_inf_of_mem_inf hp]
  have hnle : ¬ t.direction ≤ H.direction := by
    intro hle
    apply htH
    intro x hx
    have hx' : x -ᵥ p ∈ H.direction := hle (AffineSubspace.vsub_mem_direction hx hpt)
    simpa using AffineSubspace.vadd_mem_of_mem_direction hx' hpH
  have hsup : t.direction ⊔ H.direction ≤ s.direction :=
    sup_le (AffineSubspace.direction_le hts) (AffineSubspace.direction_le hHs)
  have hlt : H.direction < t.direction ⊔ H.direction :=
    lt_of_le_of_ne le_sup_right fun h => hnle (h ▸ le_sup_left)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_mono hsup
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq t.direction H.direction
  omega

/-- The **restriction** `A^t = {t ∩ H ≠ ∅ : H ∈ A − A_t}` of `A` to a flat `t` of the ambient
flat (p. 324, (3.44)): an arrangement with ambient flat `t`. -/
@[enumerative_combinatorics "def_3_11_p324_restriction"]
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
@[enumerative_combinatorics "def_3_11_p327_general_position"]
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
@[enumerative_combinatorics "def_3_11_p325_region"]
def regions : Set (Set V) := (fun x => connectedComponentIn A.complement x) '' A.complement

/-- The number `r(A) = #R(A)` of regions (p. 326). -/
@[enumerative_combinatorics "def_3_11_p326_num_regions"]
noncomputable def numRegions : ℕ := A.regions.ncard

/-- A set `R` is **relatively bounded** for `A` (p. 326) if it lies within bounded distance of
the lineality space: `R ⊆ B + lineality(A)` for a bounded set `B` (for `ambient = ⊤` in an inner
product space this is the book's "`R ∩ W` is bounded", `W` the span of the normals). -/
@[enumerative_combinatorics "def_3_11_p326_rel_bounded"]
def IsRelBounded (R : Set V) : Prop :=
  ∃ B : Set V, Bornology.IsBounded B ∧ R ⊆ B + (A.lineality : Set V)

/-- The number `b(A)` of relatively bounded regions (p. 326). -/
@[enumerative_combinatorics "def_3_11_p326_num_rel_bounded"]
noncomputable def numRelBoundedRegions : ℕ := {R ∈ A.regions | A.IsRelBounded R}.ncard

end Arrangement

/-! ### Arrangements defined over `ℤ` (p. 328) -/

/-- An arrangement **defined over `ℤ`** (p. 328): hyperplanes `α_i · x = a_i` (`i ∈ ι`) with
`α_i ∈ ℤⁿ − 0` and `a_i ∈ ℤ`. Over a field `K` the same equations give the arrangement
`IntArrangement.toArrangement K` (the book's `A` over `ℚ`, and `A_q` over `F_q`). -/
@[enumerative_combinatorics "def_3_11_p328_int_arrangement"]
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
    D.functional K i x = ∑ j, (D.α i j : K) * x j := by
  simp [functional]

/-- The flat `{x ∈ Kⁿ : ∑_j α_{ij} x_j = a_i}` over `K`. -/
def hyperplaneOver (i : ι) : AffineSubspace K (Fin n → K) where
  carrier := {x | D.functional K i x = D.a i}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
      smul_eq_mul] at *
    rw [h₁, h₂, h₃]; ring

/-- The `i`-th hyperplane over `K` is nonempty when its coefficients are not all `0` in `K`. -/
theorem nonempty_hyperplaneOver (i : ι) (h : (fun j => (D.α i j : K)) ≠ 0) :
    ((D.hyperplaneOver K i : AffineSubspace K (Fin n → K)) : Set (Fin n → K)).Nonempty := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  refine ⟨Pi.single j ((D.a i : K) / (D.α i j : K)), ?_⟩
  change D.functional K i _ = _
  rw [functional_apply, Finset.sum_eq_single j (fun k _ hk => by simp [hk])
    (by simp)]
  simp only [Pi.single_eq_same]
  exact mul_div_cancel₀ _ hj

/-- The `i`-th hyperplane over `K` has codimension `1` when its coefficients are not all `0`. -/
theorem finrank_hyperplaneOver (i : ι) (h : (fun j => (D.α i j : K)) ≠ 0) :
    finrank K (D.hyperplaneOver K i).direction + 1 =
      finrank K (⊤ : AffineSubspace K (Fin n → K)).direction := by
  obtain ⟨p, hp⟩ := D.nonempty_hyperplaneOver K i h
  have hdir : (D.hyperplaneOver K i).direction = LinearMap.ker (D.functional K i) := by
    ext v
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp, LinearMap.mem_ker]
    change D.functional K i (v + p) = D.a i ↔ _
    have hp' : D.functional K i p = D.a i := hp
    rw [map_add, hp']
    simp
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have hrange : LinearMap.range (D.functional K i) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single j (c / (D.α i j : K)), ?_⟩
    rw [functional_apply, Finset.sum_eq_single j (fun k _ hk => by simp [hk])
      (by simp)]
    simp only [Pi.single_eq_same]
    exact mul_div_cancel₀ _ hj
  have := LinearMap.finrank_range_add_finrank_ker (D.functional K i)
  rw [hrange, finrank_top, Module.finrank_self] at this
  rw [hdir, AffineSubspace.direction_top, finrank_top]
  omega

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
theorem cast_ne_zero [CharZero K] (i : ι) : (fun j => (D.α i j : K)) ≠ 0 := by
  intro h
  apply D.α_ne i
  funext j
  simpa using congrFun h j

/-- The arrangement of `D` over a field of characteristic zero (the book's `A` in `ℚⁿ`). -/
noncomputable def toArrangementOfCharZero [CharZero K] : Arrangement K (Fin n → K) :=
  D.toArrangement K (D.cast_ne_zero K)

/-- `D` has **good reduction** from `K` to `F` (p. 328): `L(A_K) ≅ L(A_F)`. -/
@[enumerative_combinatorics "def_3_11_p328_good_reduction"]
def HasGoodReduction (F : Type*) [Field F] (hK : ∀ i, (fun j => (D.α i j : K)) ≠ 0)
    (hF : ∀ i, (fun j => (D.α i j : F)) ≠ 0) : Prop :=
  Nonempty ((D.toArrangement K hK).L ≃o (D.toArrangement F hF).L)

end IntArrangement

/-! ### The Shi arrangement (p. 330) -/

/-- For `i < j`, the vector `e_i - e_j` of `ℤⁿ` is nonzero. -/
theorem single_sub_single_ne_zero {n : ℕ} {i j : Fin n} (hij : i < j) :
    (Pi.single i 1 - Pi.single j 1 : Fin n → ℤ) ≠ 0 := by
  intro h
  have := congrFun h i
  simp [hij.ne] at this

/-- The **Shi arrangement** `S_n` (p. 330, Example 3.11.12): the hyperplanes `x_i − x_j = 0` and
`x_i − x_j = 1` for `1 ≤ i < j ≤ n`, indexed by pairs `i < j` and `c ∈ {0, 1}`. -/
@[enumerative_combinatorics "def_3_11_p330_shi"]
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
@[enumerative_combinatorics "def_3_12_p333_zeta_unit"]
noncomputable def zetaUnit (α : Type*) [PartialOrder α] [DecidableEq α] [DecidableLE α]
    [LocallyFiniteOrder α] : (IncidenceAlgebra ℤ α)ˣ :=
  ⟨zeta ℤ, mu ℤ, zeta_mul_mu, mu_mul_zeta ℤ α⟩

variable {α : Type*} [PartialOrder α]

/-- A labeling `ω : P ≃ [p]` (0-based) is natural if `s < t` implies `ω(s) < ω(t)`. -/
@[enumerative_combinatorics "def_3_13_p336_natural_labeling"]
def IsNaturalLabeling {p : ℕ} (ω : α ≃ Fin p) : Prop := StrictMono ω

/-- The label word `λ(t₀, t₁) λ(t₁, t₂) ⋯ λ(t_{ℓ-1}, t_ℓ)` of a chain `t₀, t₁, …, t_ℓ` under an
edge labeling `λ`. An edge labeling of the Hasse diagram `H(P) = {(s, t) : s ⋖ t}` is modelled
as a function `lab : α → α → ℤ`, of which only the values on covers `s ⋖ t` are ever read. -/
@[enumerative_combinatorics "def_3_14_p338_hasse_edges"]
def labelWord (lab : α → α → ℤ) (l : List α) : List ℤ := List.zipWith lab l l.tail

/-- Definition 3.14.1: an edge labeling `λ` is an R-labeling if every interval `[s, t]` has a
unique saturated chain `s = t₀ ⋖ t₁ ⋖ ⋯ ⋖ t_ℓ = t` with
`λ(t₀, t₁) ≤ λ(t₁, t₂) ≤ ⋯ ≤ λ(t_{ℓ-1}, t_ℓ)`. -/
@[enumerative_combinatorics "def_3_14_1"]
def IsRLabeling (lab : α → α → ℤ) : Prop :=
  ∀ s t : α, s ≤ t → ∃! l : List α, l.head? = some s ∧ l.getLast? = some t ∧
    l.IsChain (· ⋖ ·) ∧ (labelWord lab l).IsChain (· ≤ ·)

variable (α) in
/-- An R-poset is a poset with an R-labeling (Definition 3.14.1). -/
@[enumerative_combinatorics "def_3_14_p338_r_poset"]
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
@[enumerative_combinatorics "def_3_14_p339_lower_set_label"]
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
@[enumerative_combinatorics "def_3_15_1"]
def IsPOmegaPartition (ω : α ≃ Fin p) (σ : α → ℕ) : Prop :=
  Antitone σ ∧ ∀ s t, s < t → ω t < ω s → σ t < σ s

/-- `F_{P,ω} = ∑_σ ∏_t x_t^{σ(t)}`, the sum over all `(P,ω)`-partitions, the variables indexed by
the elements of `P`. -/
@[enumerative_combinatorics "def_3_15_p341_F"]
noncomputable def pOmegaGF (ω : α ≃ Fin p) : MvPowerSeries α ℤ :=
  fun d => by classical exact if IsPOmegaPartition ω ⇑d then 1 else 0

/-- `S_w`: the maps `σ : P → ℕ` with `σ' = σ ∘ ω⁻¹ : [p] → ℕ` compatible with `w`. -/
@[enumerative_combinatorics "def_3_15_p342_S_w"]
def compatSet (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) : Set (α → ℕ) :=
  {σ | IsCompatible w (σ ∘ ω.symm)}

/-- (3.58): `F_w = ∑_{σ ∈ S_w} ∏_t x_t^{σ(t)}`. -/
@[enumerative_combinatorics "def_3_15_p343_F_w"]
noncomputable def compatGF (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) : MvPowerSeries α ℤ :=
  fun d => if IsCompatible w (⇑d ∘ ω.symm) then 1 else 0

/-- The monomial `x_{w'_1} ⋯ x_{w'_j}`, where `w'_i = j` iff `w_i = ω(t_j)`: the variable
`x_{w'_i}` is `X (ω.symm (w i))`. -/
@[enumerative_combinatorics "def_3_15_p343_w_prime"]
noncomputable def prefixMonomial (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) (j : ℕ) :
    MvPolynomial α ℤ :=
  ∏ k ∈ univ.filter (fun k : Fin p => k.val < j), MvPolynomial.X (ω.symm (w k))

/-- The numerator `∏_{j ∈ D(w)} x_{w'_1} ⋯ x_{w'_j}` of (3.59). -/
@[enumerative_combinatorics "def_3_15_p343_w_prime"]
noncomputable def compatNum (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) : MvPolynomial α ℤ :=
  ∏ j ∈ descentSet ⇑w, prefixMonomial ω w j

/-- The denominator `∏_{i=1}^p (1 - x_{w'_1} ⋯ x_{w'_i})` of (3.59). -/
@[enumerative_combinatorics "def_3_15_p343_w_prime"]
noncomputable def compatDen (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) : MvPolynomial α ℤ :=
  ∏ i ∈ Icc 1 p, (1 - prefixMonomial ω w i)

/-! ### Specializations -/

variable [Fintype α] [DecidableEq α] [DecidableLE α]

/-- `a(n)`, the number of `(P,ω)`-partitions of `n`. -/
@[enumerative_combinatorics "def_3_15_p344_G"]
noncomputable def pOmegaCount (ω : α ≃ Fin p) (n : ℕ) : ℕ :=
  {σ : α → ℕ | IsPOmegaPartition ω σ ∧ ∑ t, σ t = n}.ncard

/-- (3.62): `G_{P,ω}(x) = ∑_{n ≥ 0} a(n) x^n`. -/
@[enumerative_combinatorics "def_3_15_p344_G"]
noncomputable def pOmegaSeries (ω : α ≃ Fin p) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (pOmegaCount ω n : ℤ)

/-- (3.64): `W_{P,ω}(x) = ∑_{w ∈ L(P,ω)} x^{maj(w)}`. -/
@[enumerative_combinatorics "def_3_15_p344_W"]
noncomputable def pOmegaMajPoly (ω : α ≃ Fin p) : ℤ[X] :=
  ∑ w ∈ jordanHolderSet ω, X ^ maj ⇑w

/-- `Ω_{P,ω}(m)`: the number of `(P,ω)`-partitions `σ : P → [m]`. -/
@[enumerative_combinatorics "def_3_15_p345_order_count"]
noncomputable def pOmegaOrderCount (ω : α ≃ Fin p) (m : ℕ) : ℕ := by
  classical exact
    #((Fintype.piFinset fun _ : α => Icc 1 m).filter fun σ => IsPOmegaPartition ω σ)

/-- `e_{P,ω}(s)`: the number of surjective `(P,ω)`-partitions `σ : P → [s]`. -/
@[enumerative_combinatorics "def_3_15_p345_surj"]
noncomputable def pOmegaSurjCount (ω : α ≃ Fin p) (s : ℕ) : ℕ := by
  classical exact
    #((Fintype.piFinset fun _ : α => Icc 1 s).filter fun σ =>
      IsPOmegaPartition ω σ ∧ ∀ i ∈ Icc 1 s, ∃ t, σ t = i)

/-- The `(P,ω)`-order polynomial `Ω_{P,ω} = ∑_{s=0}^{p} e_{P,ω}(s) (X choose s)`. -/
@[enumerative_combinatorics "def_3_15_p345_order_poly"]
noncomputable def pOmegaOrderPoly (ω : α ≃ Fin p) : ℚ[X] :=
  ∑ s ∈ range (p + 1), C ((pOmegaSurjCount ω s : ℚ) / s.factorial) * descPochhammer ℚ s

/-- `H_{P,ω}(x) = ∑_{m ≥ 0} Ω_{P,ω}(m) x^m`. -/
@[enumerative_combinatorics "def_3_15_p345_H"]
noncomputable def pOmegaOrderSeries (ω : α ≃ Fin p) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (pOmegaOrderCount ω m : ℤ)

/-- The `(P,ω)`-Eulerian polynomial `A_{P,ω}(x) = ∑_{w ∈ L(P,ω)} x^{1 + des(w)}`. -/
@[enumerative_combinatorics "def_3_15_p345_A"]
noncomputable def pOmegaEulerianPoly (ω : α ≃ Fin p) : ℤ[X] :=
  ∑ w ∈ jordanHolderSet ω, X ^ (1 + des ⇑w)

omit [Fintype α] [DecidableEq α] [DecidableLE α]

/-! ### Reciprocity -/

/-- The complementary labeling `ω̄(t) = p + 1 - ω(t)` (0-based: `p - 1 - ω t`). -/
@[enumerative_combinatorics "def_3_15_p346_compl_labeling"]
def complLabeling (ω : α ≃ Fin p) : α ≃ Fin p := ω.trans Fin.revPerm

/-- `w̄ = (p + 1 - w_1) ⋯ (p + 1 - w_p)`. -/
@[enumerative_combinatorics "def_3_15_p346_compl_perm"]
def complPerm (w : Equiv.Perm (Fin p)) : Equiv.Perm (Fin p) := w.trans Fin.revPerm

/-- The field of rational functions in the variables `x_t`, `t ∈ P`. -/
@[enumerative_combinatorics "def_3_15_p346_rational"]
abbrev MvRatFunc (α : Type*) := FractionRing (MvPolynomial α ℤ)

/-- `(N, D)` presents the power series `F` as the rational function `N / D`: `D` has constant
term `1` (so it is invertible in power series) and `F · D = N`. -/
@[enumerative_combinatorics "def_3_15_p346_rational"]
def IsPresentation (F : MvPowerSeries α ℤ) (N D : MvPolynomial α ℤ) : Prop :=
  MvPolynomial.constantCoeff D = 1 ∧ F * (D : MvPowerSeries α ℤ) = N

/-- The substitution `x_t ↦ 1 / x_t`, from polynomials to rational functions: a rational function
`r = N / D` becomes `r(1/x) = invVars N / invVars D`. -/
@[enumerative_combinatorics "def_3_15_p346_rational"]
noncomputable def invVars : MvPolynomial α ℤ →ₐ[ℤ] MvRatFunc α :=
  MvPolynomial.aeval fun t => (algebraMap (MvPolynomial α ℤ) (MvRatFunc α) (MvPolynomial.X t))⁻¹

/-! ### Natural labelings -/

/-- `δ(t)`: the length of the longest chain `t = t_0 < t_1 < ⋯ < t_ℓ` with first element `t`. -/
@[enumerative_combinatorics "def_3_15_p348_delta"]
noncomputable def chainDepth (t : α) : ℕ := (coheight t).toNat

/-- `δ(P) = ∑_{t ∈ P} δ(t)`. -/
@[enumerative_combinatorics "def_3_15_p348_delta"]
noncomputable def totalChainDepth (α : Type*) [PartialOrder α] [Fintype α] : ℕ :=
  ∑ t : α, chainDepth t

/-- The `δ`-chain condition: for every `t ∈ P`, all maximal chains of `V_t = {u ∈ P : u ≥ t}`
have the same length. -/
@[enumerative_combinatorics "def_3_15_p349_delta_chain"]
def DeltaChainCondition (α : Type*) [PartialOrder α] : Prop :=
  ∀ t : α, ∃ n, IsGradedOfRank (Set.Ici t) n

/-- The `λ`-chain condition: every element of `P` lies in a chain of maximum length `ℓ(P)`. -/
@[enumerative_combinatorics "def_3_15_p350_lambda_chain"]
def LambdaChainCondition (α : Type*) [PartialOrder α] : Prop :=
  ∀ t : α, ∃ C : Set α, IsChain (· ≤ ·) C ∧ t ∈ C ∧ C.encard = posetLength α + 1

/-- `A_m(P)`: the order-reversing maps `σ : P → [m]`. -/
@[enumerative_combinatorics "def_3_15_p350_order_rev_maps"]
noncomputable def orderRevMaps (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    (m : ℕ) : Finset (α → ℕ) := by
  classical exact (Fintype.piFinset fun _ : α => Icc 1 m).filter Antitone

/-- `Ā_m(P)`: the strict order-reversing maps `σ : P → [m]`. -/
@[enumerative_combinatorics "def_3_15_p350_order_rev_maps"]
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
@[enumerative_combinatorics "def_3_16_p353_simplicial"]
def IsSimplicial : Prop :=
  ∀ t : α, ∃ k : ℕ, Nonempty (Set.Iic t ≃o Finset (Fin k))

/-- `W_i`, the number of `t ∈ P` with `[0̂,t] ≅ B_i`. -/
@[enumerative_combinatorics "def_3_16_p353_num_boolean"]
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
@[enumerative_combinatorics "def_3_16_p355_toric_h"]
noncomputable def toricF (t : α) : ℤ[X] := (toricFG α t).1

end Toric

/-! ### The `ab`-index (Section 3.17, p. 359) -/

section ABIndex

variable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]
  [BoundedOrder α]

/-- The `ab`-index `Ψ_P(a,b) = ∑_{S ⊆ [n-1]} β_P(S) u_S` of a poset with `0̂, 1̂` of rank
`n = ρ(1̂)`, with Chapter 1's characteristic monomials `u_S`. -/
@[enumerative_combinatorics "def_3_17_p359_ab_index"]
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
@[enumerative_combinatorics "def_3_17_p362_flag_span"]
noncomputable def flagHSpan (n : ℕ) : Submodule ℝ (↥(Icc 1 (n - 1)).powerset → ℝ) :=
  Submodule.span ℝ (eulerianFlagH n)

/-- `𝓖_n`, the affine span of the flag `h`-vectors of the Eulerian posets of rank `n`. -/
@[enumerative_combinatorics "def_3_17_p362_flag_affine_span"]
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
@[enumerative_combinatorics "def_3_18_2"]
structure IsBinomialPoset [LocallyFiniteOrder α] [OrderBot α] (B : ℕ → ℕ) : Prop where
  exists_infinite_chain : ∃ C : Set α, IsChain (· ≤ ·) C ∧ C.Infinite
  isGradedOfRank_Icc : ∀ s t : α, s ≤ t → IsGradedOfRank (Set.Icc s t) (intervalLength s t)
  numMaxChains_Icc : ∀ s t : α, s ≤ t → numMaxChains (Set.Icc s t) = B (intervalLength s t)

/-- The series `∑_{n ≥ 0} xⁿ / B(n)` attached to a factorial function `B`
(the image of `ζ` in Example 3.18.6). -/
@[enumerative_combinatorics "def_3_18_p368_factorial_series"]
noncomputable def factorialSeries (K : Type*) [Field K] (B : ℕ → ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun n => ((B n : K))⁻¹

/-- Example 3.18.3(c): `B(q)`, the finite-dimensional subspaces of an infinite-dimensional
vector space over `F` (here `ℕ →₀ F`), ordered by inclusion. -/
@[enumerative_combinatorics "def_3_18_p366_subspace_poset"]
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
theorem finite_Icc [Finite F] (a b : FinDimSubspace F) : (Set.Icc a b).Finite := by
  have : FiniteDimensional F b.1 := b.2
  have : Finite b.1 := Module.finite_of_finite F
  refine Set.Finite.of_finite_image (f := fun W : FinDimSubspace F => (W.1 : Set (ℕ →₀ F)))
    ((Set.toFinite (b.1 : Set (ℕ →₀ F))).finite_subsets.subset ?_) ?_
  · rintro _ ⟨W, hW, rfl⟩
    exact hW.2
  · intro W _ W' _ h
    exact Subtype.ext (SetLike.coe_injective h)

noncomputable instance [Finite F] : LocallyFiniteOrder (FinDimSubspace F) :=
  LocallyFiniteOrder.ofFiniteIcc (finite_Icc F)

end FinDimSubspace

variable [OrderBot α]

/-- Example 3.18.3(f): the Veronese subposet `P^{(k)} = {t ∈ P : k ∣ ℓ(0̂,t)}`, with the
induced order. -/
@[enumerative_combinatorics "def_3_18_p367_veronese"]
def Veronese (k : ℕ) : Type _ := {t : α // k ∣ intervalLength ⊥ t}

namespace Veronese

variable {α} (k : ℕ)

instance : PartialOrder (Veronese α k) :=
  inferInstanceAs (PartialOrder {t : α // k ∣ intervalLength ⊥ t})

open Classical in
noncomputable instance [LocallyFiniteOrder α] : LocallyFiniteOrder (Veronese α k) :=
  inferInstanceAs (LocallyFiniteOrder {t : α // k ∣ intervalLength ⊥ t})

/-- The interval `[⊥, ⊥]` has length `0`. -/
theorem intervalLength_bot_bot : intervalLength (⊥ : α) ⊥ = 0 := by
  have : Unique (Set.Icc (⊥ : α) ⊥) :=
    ⟨⟨⟨⊥, le_rfl, le_rfl⟩⟩, fun x => Subtype.ext (le_antisymm x.2.2 x.2.1)⟩
  simp [intervalLength, posetLength, Order.krullDim_eq_zero_of_unique]

instance : OrderBot (Veronese α k) where
  bot := ⟨⊥, by rw [intervalLength_bot_bot]; exact dvd_zero k⟩
  bot_le t := show (⊥ : α) ≤ t.1 from bot_le

end Veronese

end Binomial

/-! ### The reduced incidence algebra (Section 3.18) -/

section Reduced

variable (K : Type*) [Field K] {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

/-- p. 367: `f ∈ I(P)` lies in `R(P)`: `f(s,t) = f(s',t')` whenever `ℓ(s,t) = ℓ(s',t')`. -/
@[enumerative_combinatorics "def_3_18_p367_reduced_incidence"]
def IsReducedIncidence (f : IncidenceAlgebra K α) : Prop :=
  ∀ s t s' t' : α, s ≤ t → s' ≤ t' → intervalLength s t = intervalLength s' t' →
    f s t = f s' t'

variable (α) [DecidableEq α]

/-- The reduced incidence algebra `R(P)`: the subalgebra of `I(P)` generated by the reduced
incidence functions. By Theorem 3.18.4(a) its elements are exactly the reduced incidence
functions when `P` is binomial. -/
@[enumerative_combinatorics "def_3_18_p367_reduced_algebra"]
noncomputable def reducedIncidenceAlgebra : Subalgebra K (IncidenceAlgebra K α) :=
  Algebra.adjoin K {f | IsReducedIncidence K f}

end Reduced

/-! ### Rank-selected intervals (Section 3.19) -/

section RankSelected

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

open Classical in
/-- (3.93): the rank-selected interval `[s,t]_S = {u ∈ [s,t] : u = s, u = t, or ℓ(s,u) ∈ S}`. -/
@[enumerative_combinatorics "def_3_19_p371_rank_selected_interval"]
noncomputable def rankSelectedInterval (S : Set ℕ) (s t : α) : Finset α :=
  (Icc s t).filter fun u => u = s ∨ u = t ∨ intervalLength s u ∈ S

/-- For `s ≤ t`, the bottom element `s` lies in the rank-selected interval `[s,t]_S`. -/
theorem left_mem_rankSelectedInterval (S : Set ℕ) {s t : α} (h : s ≤ t) :
    s ∈ rankSelectedInterval S s t := by
  classical
  simp [rankSelectedInterval, h]

/-- For `s ≤ t`, the top element `t` lies in the rank-selected interval `[s,t]_S`. -/
theorem right_mem_rankSelectedInterval (S : Set ℕ) {s t : α} (h : s ≤ t) :
    t ∈ rankSelectedInterval S s t := by
  classical
  simp [rankSelectedInterval, h]

variable (K : Type*) [Ring K]

open Classical in
/-- p. 371: `μ_S(s,t)`, the Möbius function of the subposet `[s,t]_S` evaluated at `(s,t)`
(`0` when `s ≰ t`). -/
@[enumerative_combinatorics "def_3_19_p371_mu_S"]
noncomputable def rankSelectedMu (S : Set ℕ) (s t : α) : K :=
  if h : s ≤ t then
    IncidenceAlgebra.mu K (α := ↥(rankSelectedInterval S s t))
      ⟨s, left_mem_rankSelectedInterval S h⟩ ⟨t, right_mem_rankSelectedInterval S h⟩
  else 0

end RankSelected

/-- Proposition 3.19.4: `f_{n,k}(q) = ∑ q^{inv(w)}`, the sum over the permutations `w` of `[n]`
with descent set `D(w) = {i ∈ [n-1] : k ∣ i}`. -/
@[enumerative_combinatorics "def_3_19_p372_f_nk"]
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
@[enumerative_combinatorics "def_3_20_p374_label_function"]
def labelFn {n : ℕ} (f : α ≃ Fin n) : α → ℕ := fun x => f x

variable [Fintype α]

/-- The dual labelling `f*(t) = p + 1 - f(t)` on the dual poset `P*`, for labels `0, …, p - 1`:
`g*(t) = p - 1 - g(t)`, where `p = #P`. -/
@[enumerative_combinatorics "def_3_20_p375_dual_extension"]
def dualLabel (g : α → ℕ) : αᵒᵈ → ℕ := fun x => Fintype.card α - 1 - g (OrderDual.ofDual x)

end Labels

section Promotion

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

open Classical in
/-- One sliding step of promotion inside the region `S`: among the elements of `S` covering `t`
in the subposet `S`, the one with the smallest label `g`, or `none` if `t` is maximal in `S`. -/
@[enumerative_combinatorics "def_3_20_p374_slide_next"]
noncomputable def slideNext (S : Finset α) (g : α → ℕ) (t : α) : Option α :=
  if h : (S.filter fun u => t < u ∧ ∀ w ∈ S, ¬ (t < w ∧ w < u)).Nonempty then
    some (Classical.choose (Finset.exists_min_image _ g h))
  else none

/-- The promotion chain in the region `S` starting at `t`: `t = t₁ ⋖ t₂ ⋖ ⋯ ⋖ t_k`, each
`t_{i+1} = slideNext S g t_i`, stopping at a maximal element of `S` (with `n` steps of fuel). -/
@[enumerative_combinatorics "def_3_20_p374_promotion_chain"]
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
@[enumerative_combinatorics "def_3_20_p374_promote_on"]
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
@[enumerative_combinatorics "def_3_20_p374_promotion"]
noncomputable def promotion (g : α → ℕ) : α → ℕ := promoteOn Finset.univ g

/-- Evacuation on the region `S` with `n` steps: promote on `S`, freeze the largest label
`#S - 1` (`0`-based), and continue on the elements of `S` with smaller labels. -/
@[enumerative_combinatorics "def_3_20_p374_evacuate_on"]
noncomputable def evacuateOn : ℕ → Finset α → (α → ℕ) → (α → ℕ)
  | 0, _, g => g
  | n + 1, S, g => evacuateOn n (S.filter fun x => promoteOn S g x + 1 < S.card) (promoteOn S g)

/-- The evacuation `fε` of a linear extension, on its label function `g`: apply `∂`, freeze the
label `p`, apply `∂` to the elements labelled `1, …, p - 1`, freeze `p - 1`, and so on until
every label is frozen. -/
@[enumerative_combinatorics "def_3_20_p374_evacuation"]
noncomputable def evacuation (g : α → ℕ) : α → ℕ := evacuateOn (Fintype.card α) Finset.univ g

/-- The dual evacuation `fε* = (f*ε)*`, with `ε` computed in the dual poset `P*`. -/
@[enumerative_combinatorics "def_3_20_p375_dual_evacuation"]
noncomputable def dualEvacuation (g : α → ℕ) : α → ℕ :=
  fun x => Fintype.card α - 1 - evacuation (dualLabel g) (OrderDual.toDual x)

end Promotion

section Words

/-- The relations (3.101) on a family `τ_0, τ_1, …` in a monoid: `τ_i² = 1`, and `τ_i τ_j =
τ_j τ_i` whenever `|i - j| > 1`. -/
@[enumerative_combinatorics "def_3_20_p376_tau_relations"]
def IsTauFamily {H : Type*} [Monoid H] (τ : ℕ → H) : Prop :=
  (∀ i, τ i * τ i = 1) ∧ ∀ i j, i + 1 < j → τ i * τ j = τ j * τ i

/-- The word `δ_j = τ₁ τ₂ ⋯ τ_j`, as its list of indices `[1, 2, …, j]`. -/
@[enumerative_combinatorics "def_3_20_p376_delta_gamma"]
def deltaWord (j : ℕ) : List ℕ := List.range' 1 j

/-- The word `γ_j = δ_j δ_{j-1} ⋯ δ₁`, as a list of indices. -/
@[enumerative_combinatorics "def_3_20_p376_gamma"]
def gammaWord (j : ℕ) : List ℕ := ((List.range j).reverse.map fun i => deltaWord (i + 1)).flatten

/-- The word `γ*_j = (τ_j ⋯ τ₁)(τ_j ⋯ τ₂) ⋯ (τ_j τ_{j-1})(τ_j)`, as a list of indices. -/
@[enumerative_combinatorics "def_3_20_p376_gamma_star"]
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
@[enumerative_combinatorics "def_3_21_1"]
structure IsDifferential [OrderBot α] [LocallyFiniteOrder α] (r : ℕ) : Prop where
  pos : 0 < r
  isGraded : IsGraded α
  card_up : ∀ t : α, {u | t ⋖ u}.encard = {s | s ⋖ t}.encard + r
  card_common : ∀ s t : α, s ≠ t →
    {u | u ⋖ s ∧ u ⋖ t}.encard = {u | s ⋖ u ∧ t ⋖ u}.encard

/-- The level `P_n` of the elements of rank `n` (p. 382); `p_n` is `(rankLevel α n).ncard`. -/
@[enumerative_combinatorics "def_3_21_p382_level"]
def rankLevel (n : ℕ) : Set α := {t | posetRank t = n}

end Differential

section Operators

variable (K : Type*) [CommRing K] (α : Type*) [PartialOrder α]

open Classical in
/-- The up operator `U` on `K̂P = α → K` (p. 381): `U s = ∑_{t ⋗ s} t`, extended continuously,
so the coefficient of `t` in `U f` is `∑_{s ⋖ t} f s` (taken to be `0` if `t` covers infinitely
many elements, which never happens under (D1)). -/
@[enumerative_combinatorics "def_3_21_p381_up_down"]
noncomputable def upOp : Module.End K (α → K) :=
  LinearMap.pi fun t =>
    if h : {s : α | s ⋖ t}.Finite then ∑ s ∈ h.toFinset, LinearMap.proj s else 0

open Classical in
/-- The down operator `D` on `K̂P = α → K` (p. 381): `D s = ∑_{t ⋖ s} t`, extended continuously,
so the coefficient of `t` in `D f` is `∑_{u ⋗ t} f u` (taken to be `0` if `t` is covered by
infinitely many elements). -/
@[enumerative_combinatorics "def_3_21_p381_down"]
noncomputable def downOp : Module.End K (α → K) :=
  LinearMap.pi fun t =>
    if h : {u : α | t ⋖ u}.Finite then ∑ u ∈ h.toFinset, LinearMap.proj u else 0

end Operators

section Counts

variable (α : Type*) [PartialOrder α] [OrderBot α]

/-- `e(t)`, the number of saturated chains `0̂ = t₀ ⋖ t₁ ⋖ ⋯ ⋖ tₙ = t`, `n = ρ(t)`
(Example 3.21.5). -/
@[enumerative_combinatorics "def_3_21_p382_num_sat_chains"]
noncomputable def numSatChains (t : α) : ℕ :=
  Nat.card {c : Fin (posetRank t + 1) → α //
    c 0 = ⊥ ∧ c (Fin.last _) = t ∧ ∀ i : Fin (posetRank t), c i.castSucc ⋖ c i.succ}

/-- `κ_ℓ`, the number of Hasse walks of length `ℓ` from `0̂` to `0̂` (p. 384). -/
@[enumerative_combinatorics "def_3_21_p384_kappa"]
noncomputable def numClosedHasseWalks (ℓ : ℕ) : ℕ :=
  Nat.card {w : (SimpleGraph.hasse α).Walk ⊥ ⊥ // w.length = ℓ}

/-- `α(0 → n) = ∑_{t ∈ P_n} e(t)` (p. 386). -/
@[enumerative_combinatorics "def_3_21_p386_alpha_delta"]
noncomputable def alphaZero (n : ℕ) : ℕ := ∑ᶠ t ∈ rankLevel α n, numSatChains α t

/-- `δ_n`, the number of Hasse walks of length `n` from `0̂`, with any ending element (p. 386). -/
@[enumerative_combinatorics "def_3_21_p386_delta"]
noncomputable def numHasseWalksFromBot (n : ℕ) : ℕ :=
  Nat.card (Σ t : α, {w : (SimpleGraph.hasse α).Walk ⊥ t // w.length = n})

end Counts

/-- `α(n → n + k)`, the number of chains `tₙ ⋖ tₙ₊₁ ⋖ ⋯ ⋖ tₙ₊ₖ` with `ρ(tₙ) = n` (p. 386);
`α(n → n) = #Pₙ`. -/
@[enumerative_combinatorics "def_3_21_p386_alpha_up"]
noncomputable def upChainCount (α : Type*) [PartialOrder α] (n k : ℕ) : ℕ :=
  Nat.card {c : Fin (k + 1) → α // posetRank (c 0) = n ∧ ∀ i : Fin k, c i.castSucc ⋖ c i.succ}

section Exp

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- `e^{ax} = ∑_{n ≥ 0} aⁿ xⁿ / n!` for `a` in a (possibly noncommutative) `ℚ`-algebra `A`,
as an element of `A⟦x⟧` (p. 383). -/
@[enumerative_combinatorics "def_3_21_p383_exp_series"]
noncomputable def expSeries (a : A) : PowerSeries A :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • a ^ n

/-- The action of a power series `F = ∑ Fₙ xⁿ` with operator coefficients on a vector `v ∈ K̂P`:
the vector of power series `t ↦ ∑ₙ (Fₙ v)(t) xⁿ` (p. 383, "the action of `f(U)` on `K̂P` is
well-defined"). -/
@[enumerative_combinatorics "def_3_21_p383_series_action"]
noncomputable def seriesAction {K α : Type*} [CommRing K] (F : PowerSeries (Module.End K (α → K)))
    (v : α → K) : α → PowerSeries K :=
  fun t => PowerSeries.mk fun n => (PowerSeries.coeff n F v) t

end Exp

section Levels

variable (K : Type*) [CommRing K] (α : Type*) [PartialOrder α]

/-- `P_{j-1,j}`: the Hasse diagram of `P` restricted to `P_{j-1} ∪ P_j`, an undirected bipartite
graph (p. 388); its adjacency matrix is `(twoLevelHasse α j).adjMatrix ℂ`. -/
@[enumerative_combinatorics "def_3_21_p388_adjacency"]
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
@[enumerative_combinatorics "def_4_1_p535_rational_series"]
def IsRationalSeries {K : Type*} [Field K] (F : PowerSeries K) : Prop :=
  ∃ P Q : K[X], Q.coeff 0 ≠ 0 ∧ F * (Q : PowerSeries K) = (P : PowerSeries K)

/-- The Hadamard product `F ∗ G = ∑ f(n) g(n) xⁿ` of `F = ∑ f(n) xⁿ` and `G = ∑ g(n) xⁿ`
(p. 542). -/
@[enumerative_combinatorics "def_4_2_p542_hadamard"]
noncomputable def hadamardProd {R : Type*} [Semiring R] (F G : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff n F * PowerSeries.coeff n G

end RationalSeries

/-! ### Quasipolynomials (Section 4.4) -/

section Quasipolynomials

variable {K : Type*}

/-- `f : ℕ → K` is a quasipolynomial of quasiperiod `N > 0`: there are polynomials
`f₀, …, f_{N-1}` with `f(n) = fᵢ(n)` whenever `n ≡ i (mod N)` (p. 546). The constituent of the
residue class `i` is `p i`. -/
@[enumerative_combinatorics "def_4_4_p546_quasipolynomial"]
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
@[enumerative_combinatorics "def_4_5_p548_solutions"]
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
@[enumerative_combinatorics "def_4_5_p548_positive"]
def posSolSet (Φ : Matrix κ ι ℤ) : Set (ι → ℕ) := {α | α ∈ solMonoid Φ ∧ ∀ i, 0 < α i}

/-- The monoid `E_Φ` is positive: the system has a solution in `ℙ^ι` (p. 548). -/
def IsPositiveMonoid (Φ : Matrix κ ι ℤ) : Prop := (posSolSet Φ).Nonempty

/-- The generating function `G(x) = ∑_{α ∈ G} x^α` of a set `G ⊆ ℕ^ι`, so that `E(x)` and `Ē(x)`
of (4.11) and (4.12) are `setGF (solMonoid Φ)` and `setGF (posSolSet Φ)` (p. 548). -/
@[enumerative_combinatorics "def_4_5_p548_gf"]
noncomputable def setGF (G : Set (ι → ℕ)) : MvPowerSeries ι ℤ :=
  fun d => by classical exact if ⇑d ∈ G then 1 else 0

/-- The monomial `x^β = ∏ᵢ xᵢ^{βᵢ}`. -/
noncomputable def monoVec (β : ι → ℕ) : MvPolynomial ι ℤ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) 1

/-- The vector `α ∈ ℕ^ι` as a vector of `ℚ^ι`. -/
def castQ (α : ι → ℕ) : ι → ℚ := fun i => (α i : ℚ)

/-- The `ℕ`-solutions of the system `Φα = 0`, `Ψα ≥ 0` of equations and inequalities (p. 548). -/
@[enumerative_combinatorics "def_4_5_p548_ineq"]
def ineqSolSet {μ : Type*} [Fintype μ] (Φ : Matrix κ ι ℤ) (Ψ : Matrix μ ι ℤ) : Set (ι → ℕ) :=
  {α | Φ.mulVec (fun i => (α i : ℤ)) = 0 ∧ ∀ j, 0 ≤ Ψ.mulVec (fun i => (α i : ℤ)) j}

/-- The matrix `[Φ 0; Ψ -I]` of the system obtained from `Φα = 0`, `Ψα ≥ 0` by introducing one
slack variable for each inequality (pp. 548-549). -/
@[enumerative_combinatorics "def_4_5_p549_slack_matrix"]
def slackMatrix {μ : Type*} [Fintype μ] [DecidableEq μ] (Φ : Matrix κ ι ℤ) (Ψ : Matrix μ ι ℤ) :
    Matrix (κ ⊕ μ) (ι ⊕ μ) ℤ :=
  Matrix.fromBlocks Φ 0 Ψ (-1)

/-- The cone `C` of solutions of (4.10) in nonnegative rational numbers (p. 551). -/
@[enumerative_combinatorics "def_4_5_p551_cone"]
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
@[enumerative_combinatorics "def_4_5_p551_dim"]
noncomputable def solDim (Φ : Matrix κ ι ℤ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (solCone Φ : Set (ι → ℚ)))

/-- The support `supp α = {i : αᵢ ≠ 0}` of a vector `α ∈ ℕ^ι` (p. 551). -/
@[enumerative_combinatorics "def_4_5_p551_support"]
def vecSupp (α : ι → ℕ) : Set ι := {i | α i ≠ 0}

/-- `β` is a completely fundamental element of a monoid `E`: `β ≠ 0`, and whenever
`nβ = α + α'` with `n ∈ ℙ` and `α, α' ∈ E`, then `α = iβ` and `α' = (n - i)β` for some
`0 ≤ i ≤ n` (p. 555). -/
@[enumerative_combinatorics "def_4_5_p555_cf"]
def IsCompletelyFundamental {M : Type*} [AddMonoid M] (E : Set M) (β : M) : Prop :=
  β ∈ E ∧ β ≠ 0 ∧ ∀ n : ℕ, 0 < n → ∀ α ∈ E, ∀ α' ∈ E, n • β = α + α' →
    ∃ i ≤ n, α = i • β ∧ α' = (n - i) • β

/-- The set `CF(E)` of completely fundamental elements of `E` (p. 555). -/
def cfSet {M : Type*} [AddMonoid M] (E : Set M) : Set M := {β | IsCompletelyFundamental E β}

/-- The number `g(r)` of solutions `α ∈ E_Φ` with `a₁α₁ + ⋯ + a_mα_m = r` (p. 559). -/
@[enumerative_combinatorics "def_4_5_p559_level"]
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
@[enumerative_combinatorics "def_4_5_p549_face"]
def IsExtremeRay (C R : PointedCone 𝕜 V) : Prop := R.IsFaceOf C ∧ coneDim R = 1

/-- The boundary `∂C` of a cone: the union of its facets, the faces of dimension
`dim C - 1` (p. 550). -/
@[enumerative_combinatorics "def_4_5_p550_boundary"]
def coneBoundary (C : PointedCone 𝕜 V) : Set V :=
  ⋃ (F : PointedCone 𝕜 V) (_ : F.IsFaceOf C) (_ : coneDim F + 1 = coneDim C), (F : Set V)

/-- `Γ` is a triangulation of the cone `C`: a finite set of simplicial cones whose union is `C`,
containing every face of each of its members, any two of which meet in a common face (p. 550). -/
@[enumerative_combinatorics "def_4_5_p550_triangulation"]
structure IsTriangulation (C : PointedCone 𝕜 V) (Γ : Finset (PointedCone 𝕜 V)) : Prop where
  simplicial : ∀ σ ∈ Γ, σ.IsSimplicial
  cover : ⋃ σ ∈ Γ, (σ : Set V) = C
  face_mem : ∀ σ ∈ Γ, ∀ F : PointedCone 𝕜 V, F.IsFaceOf σ → F ∈ Γ
  inter_face : ∀ σ ∈ Γ, ∀ τ ∈ Γ, (σ ⊓ τ).IsFaceOf σ ∧ (σ ⊓ τ).IsFaceOf τ

/-- `Γ̂`, the faces of a triangulation `Γ` ordered by inclusion with a `1̂` adjoined (p. 550).
A type synonym of `WithTop {σ // σ ∈ Γ}`, so that its interval structure is the one given
below. -/
@[enumerative_combinatorics "def_4_5_p550_triang_hat"]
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
@[enumerative_combinatorics "def_4_5_p551_lattice_pts"]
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
@[enumerative_combinatorics "def_4_1_p535_expansion"]
def IsExpansion (F : PowerSeries K) (r : RatFunc K) : Prop :=
  (HahnSeries.ofPowerSeries ℤ K F : LaurentSeries K) = (r : LaurentSeries K)

/-- A nonzero polynomial does not vanish at `1/x`. -/
theorem aeval_inv_X_ne_zero {p : K[X]} (hp : p ≠ 0) :
    aeval (RatFunc.X⁻¹ : RatFunc K) p ≠ 0 := by
  have h : Transcendental K (RatFunc.X⁻¹ : RatFunc K) := fun ha =>
    RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp ha)
  exact fun h0 => h ⟨p, hp, h0⟩

/-- The substitution `x ↦ 1/x` on the field `K(x)` of rational functions:
`r(x) ↦ r(1/x)` (p. 541). -/
@[enumerative_combinatorics "def_4_2_p541_inv_subst"]
noncomputable def ratFuncInvX : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (aeval (RatFunc.X⁻¹ : RatFunc K)) fun _ hp =>
    mem_nonZeroDivisors_of_ne_zero (aeval_inv_X_ne_zero (nonZeroDivisors.ne_zero hp))

end Field

section Recurrence

variable [Semiring K]

/-- The linear recurrence (4.2) attached to `Q = 1 + α₁ x + ⋯ + α_d x^d` (`d = deg Q`):
`f(n + d) + α₁ f(n + d - 1) + ⋯ + α_d f(n) = 0` for all `n ∈ ℕ`, written with the
coefficients `Q.coeff i = αᵢ` of `Q` (p. 535). -/
@[enumerative_combinatorics "def_4_1_p535_linear_recurrence"]
def SatisfiesRecurrence (Q : K[X]) (f : ℕ → K) : Prop :=
  ∀ n : ℕ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0

/-- The linear recurrence (4.2) attached to `Q` for a function on `ℤ`: it holds for all
`n ∈ ℤ` (p. 540). -/
@[enumerative_combinatorics "def_4_2_p540_recurrence_int"]
def SatisfiesRecurrenceInt (Q : K[X]) (f : ℤ → K) : Prop :=
  ∀ n : ℤ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0

end Recurrence

/-- The function `n ↦ ∑ᵢ Pᵢ(n) γᵢⁿ` on `ℤ` of (4.3), for polynomials `P₁, …, P_k` and nonzero
scalars `γ₁, …, γ_k` (p. 536; p. 540: `n` may be negative). -/
@[enumerative_combinatorics "def_4_1_p536_exp_poly_sum"]
noncomputable def expPolySum [Field K] {k : ℕ} (P : Fin k → K[X]) (γ : Fin k → K) (n : ℤ) : K :=
  ∑ i, (P i).eval (n : K) * γ i ^ n

/-- The exceptional correction `f₁` of Proposition 4.2.2 for `∑ f(n) xⁿ = P(x)/Q(x)`: writing
`P/Q = L(x) + R(x)/Q(x)` with `deg R < deg Q` (division algorithm, (4.7)), `f₁(n) = -[xⁿ] L`.
Its support is the exceptional set `E_f`, and `m(f) = max E_f` (pp. 539-540). -/
@[enumerative_combinatorics "def_4_2_p539_exceptional_set"]
noncomputable def exceptionalCorrection [Field K] (P Q : K[X]) : ℕ →₀ K :=
  Finsupp.onFinset (P / Q).support (fun n => -(P / Q).coeff n) fun n h => by
    simpa using h

/-- For `f : ℤ → K`, the power series `F̄(x) = ∑_{n ≥ 1} f(-n) xⁿ` (p. 541). -/
@[enumerative_combinatorics "def_4_2_p541_neg_series"]
noncomputable def negSeries [Semiring K] (f : ℤ → K) : PowerSeries K :=
  PowerSeries.mk fun n => if n = 0 then 0 else f (-(n : ℤ))

section Quasipolynomials

variable [Semiring K]

/-- `f : ℕ → K` is a quasipolynomial of quasiperiod `N` and degree at most `d`: its constituents
`f₀, …, f_{N-1}` all have degree at most `d` (p. 546). -/
@[enumerative_combinatorics "def_4_4_p546_degree_le"]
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
@[enumerative_combinatorics "def_4_5_p550_boundary_faces"]
noncomputable def triangBoundary (C : PointedCone 𝕜 V) (Γ : Finset (PointedCone 𝕜 V)) :
    Finset (PointedCone 𝕜 V) :=
  Γ.filter fun σ => (σ : Set V) ⊆ coneBoundary C

open Classical in
/-- The interior `Γ° = Γ - ∂Γ` of a triangulation `Γ` of `C` (p. 550). -/
@[enumerative_combinatorics "def_4_5_p550_interior_faces"]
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
@[enumerative_combinatorics "def_4_5_p553_simplicial_monoid"]
def simplicialMonoid {t : ℕ} (α : Fin t → ι → ℕ) : Set (ι → ℕ) :=
  {γ | ∃ n : ℕ, 0 < n ∧ ∃ c : Fin t → ℕ, n • γ = ∑ i, c i • α i}

/-- `α₁, …, α_t` are quasigenerators of `F ⊆ ℕ^ι`: they are linearly independent and `F` is
their simplicial monoid (p. 553). -/
@[enumerative_combinatorics "def_4_5_p553_simplicial_monoid"]
def IsQuasigenerators (F : Set (ι → ℕ)) {t : ℕ} (α : Fin t → ι → ℕ) : Prop :=
  LinearIndependent ℚ (fun i => castQ (α i)) ∧ F = simplicialMonoid α

/-- `F ⊆ ℕ^ι` is a simplicial monoid: it has a set of quasigenerators (p. 553). -/
@[enumerative_combinatorics "def_4_5_p553_simplicial_monoid"]
def IsSimplicialMonoid (F : Set (ι → ℕ)) : Prop :=
  ∃ (t : ℕ) (α : Fin t → ι → ℕ), IsQuasigenerators F α

/-- The interior `F̄ = {γ ∈ ℕ^ι : nγ = a₁α₁ + ⋯ + a_tα_t for some n ∈ ℙ and aᵢ ∈ ℙ}` of the
simplicial monoid with quasigenerators `α₁, …, α_t` (p. 553, (4.21)). -/
@[enumerative_combinatorics "def_4_5_p553_interior"]
def simplicialInterior {t : ℕ} (α : Fin t → ι → ℕ) : Set (ι → ℕ) :=
  {γ | ∃ n : ℕ, 0 < n ∧ ∃ c : Fin t → ℕ, (∀ i, 0 < c i) ∧ n • γ = ∑ i, c i • α i}

/-- `D_F = {γ ∈ ℕ^ι : γ = a₁α₁ + ⋯ + a_tα_t, 0 ≤ aᵢ < 1}` (p. 553, (4.22)). -/
@[enumerative_combinatorics "def_4_5_p553_para"]
def paraSet {t : ℕ} (α : Fin t → ι → ℕ) : Set (ι → ℕ) :=
  {γ | ∃ b : Fin t → ℚ, (∀ i, 0 ≤ b i ∧ b i < 1) ∧ castQ γ = ∑ i, b i • castQ (α i)}

/-- `D̄_F = {γ ∈ ℕ^ι : γ = a₁α₁ + ⋯ + a_tα_t, 0 < aᵢ ≤ 1}` (p. 553, (4.23)). -/
@[enumerative_combinatorics "def_4_5_p553_para"]
def paraSetBar {t : ℕ} (α : Fin t → ι → ℕ) : Set (ι → ℕ) :=
  {γ | ∃ b : Fin t → ℚ, (∀ i, 0 < b i ∧ b i ≤ 1) ∧ castQ γ = ∑ i, b i • castQ (α i)}

variable [Fintype ι]

/-- The denominator `D(x) = ∏_{β ∈ CF(F)} (1 - x^β)` of Theorem 4.5.11 (p. 556). -/
@[enumerative_combinatorics "def_4_5_p556_cf_denom"]
noncomputable def cfDenom (F : Set (ι → ℕ)) : MvPolynomial ι ℤ :=
  ∏ᶠ β ∈ cfSet F, (1 - monoVec β)

/-- The Laurent monomial `x^γ = ∏ᵢ xᵢ^{γᵢ}` of `γ ∈ ℤ^ι`, a rational function (p. 558). -/
@[enumerative_combinatorics "def_4_5_p558_laurent_mono"]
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
@[enumerative_combinatorics "def_4_6_p561_magic_square"]
noncomputable def magicCount (n r : ℕ) : ℕ :=
  {A : Matrix (Fin n) (Fin n) ℕ | IsMagicSquare r A}.ncard

/-- The monoid `E` of `n × n` matrices over `ℕ` all of whose line sums are equal, the
`ℕ`-solutions of (4.27) (p. 561). -/
@[enumerative_combinatorics "def_4_6_p561_equal_line_sum_monoid"]
def equalLineSumMonoid (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {A | ∃ r, IsMagicSquare r A}

/-- `S_n(r)`, the number of symmetric `n × n` magic squares of line sum `r` (p. 564). -/
@[enumerative_combinatorics "def_4_6_p564_symmetric_magic"]
noncomputable def symMagicCount (n r : ℕ) : ℕ :=
  {A : Matrix (Fin n) (Fin n) ℕ | A.IsSymm ∧ IsMagicSquare r A}.ncard

/-- The monoid of symmetric `n × n` matrices over `ℕ` all of whose line sums are equal
(p. 565, Lemma 4.6.3). -/
@[enumerative_combinatorics "def_4_6_p565_sym_monoid"]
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
@[enumerative_combinatorics "def_4_6_p566_rational_polytope"]
def IsRationalPolytope (P : Set (ι → ℝ)) : Prop :=
  ∃ s : Finset (ι → ℚ), P = convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))

/-- `P ⊆ ℝ^ι` is an integral convex polytope: the convex hull of finitely many points with
integer coordinates (p. 569). -/
@[enumerative_combinatorics "def_4_6_p569_integral_polytope"]
def IsIntegralPolytope (P : Set (ι → ℝ)) : Prop :=
  ∃ s : Finset (ι → ℤ), P = convexHull ℝ (intVec '' (s : Set (ι → ℤ)))

/-- The dimension `dim P` of `P ⊆ ℝ^ι`, the dimension of its affine span (p. 566). For `P = ∅`
this is `0`, not `-1`; every statement about `dim P` assumes `P` nonempty. -/
@[enumerative_combinatorics "def_4_6_p566_dim"]
noncomputable def polytopeDim (P : Set (ι → ℝ)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ P).direction

/-- The bounded or unbounded polyhedron `{α ∈ ℝ^ι : α · δᵢ ≤ aᵢ for 1 ≤ i ≤ k}` cut out by
finitely many rational linear inequalities (p. 566). -/
@[enumerative_combinatorics "def_4_6_p566_h_polyhedron"]
def hPolyhedron {k : ℕ} (δ : Fin k → ι → ℚ) (a : Fin k → ℚ) : Set (ι → ℝ) :=
  {α | ∀ i, ∑ j, α j * (δ i j : ℝ) ≤ (a i : ℝ)}

/-- The lattice points `S ∩ ℤ^ι` of a set `S ⊆ ℝ^ι`. -/
def latticePoints (S : Set (ι → ℝ)) : Set (ι → ℤ) := {z | intVec z ∈ S}

/-- `i(P, n) = #(nP ∩ ℤ^ι)`, the number of lattice points of the dilate `nP` (p. 566). -/
@[enumerative_combinatorics "def_4_6_p566_lattice_count"]
noncomputable def ehrhartCount (P : Set (ι → ℝ)) (n : ℕ) : ℕ :=
  (latticePoints ((n : ℝ) • P)).ncard

/-- `ī(P, n) = #(nP° ∩ ℤ^ι)`, the number of lattice points of the dilate of the relative interior
`P°` (Mathlib's `intrinsicInterior`) of `P` (p. 566). -/
@[enumerative_combinatorics "def_4_6_p566_interior_lattice_count"]
noncomputable def interiorEhrhartCount (P : Set (ι → ℝ)) (n : ℕ) : ℕ :=
  (latticePoints ((n : ℝ) • intrinsicInterior ℝ P)).ncard

/-- The monoid `E_P ⊆ ℕ^ι × ℕ` of the polyhedron cut out by `α · δᵢ ≤ aᵢ`: the pairs `(γ, t)`
with `γ · δᵢ ≤ aᵢ t` for all `i` (p. 567). -/
@[enumerative_combinatorics "def_4_6_p567_ehrhart_monoid"]
def ehrhartMonoid {k : ℕ} (δ : Fin k → ι → ℚ) (a : Fin k → ℚ) : Set ((ι → ℕ) × ℕ) :=
  {x | ∀ i, ∑ j, (x.1 j : ℚ) * δ i j ≤ a i * x.2}

/-- `den α`, the least positive integer `q` with `qα ∈ ℤ^ι` (p. 567): the least common multiple
of the denominators of the coordinates. -/
@[enumerative_combinatorics "def_4_6_p567_den"]
def vecDen (a : ι → ℚ) : ℕ := Finset.univ.lcm fun i => (a i).den

/-- The Ehrhart series `F(P, λ) = 1 + ∑_{n ≥ 1} i(P, n) λⁿ` (p. 567). -/
@[enumerative_combinatorics "def_4_6_p567_ehrhart_series"]
noncomputable def ehrhartSeries (P : Set (ι → ℝ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 1 else (ehrhartCount P n : ℚ)

/-- The vertices `V` of the polytope `conv s`, as the elements of `s` that are extreme points of
`conv s` (p. 566). -/
noncomputable def polytopeVertices (s : Finset (ι → ℚ)) : Finset (ι → ℚ) := by
  classical
  exact s.filter fun a => ratVec a ∈ (convexHull ℝ (ratVec '' (s : Set (ι → ℚ)))).extremePoints ℝ

/-- The denominator `D(λ) = ∏_{α ∈ V} (1 - λ^{den α})` of the Ehrhart series of `conv s`, `V`
its vertex set (p. 567, Theorem 4.6.8). -/
@[enumerative_combinatorics "def_4_6_p567_ehrhart_denominator"]
noncomputable def ehrhartDenominator (s : Finset (ι → ℚ)) : ℚ[X] :=
  ∏ a ∈ polytopeVertices s, (1 - X ^ vecDen a)

/-- `ψ : ℝ^d → ℝ^ι` is a lattice chart of `P`: an injective affine map onto the affine span of `P`
under which a point of `ℝ^d` is integral exactly when its image is. Its inverse is the map
`φ : aff(P) → ℝ^d` of p. 569 with `φ(aff(P) ∩ ℤ^ι) = ℤ^d`. -/
@[enumerative_combinatorics "def_4_6_p569_lattice_chart"]
def IsLatticeChart (P : Set (ι → ℝ)) {d : ℕ} (ψ : (Fin d → ℝ) →ᵃ[ℝ] (ι → ℝ)) : Prop :=
  Function.Injective ψ ∧ Set.range ψ = (affineSpan ℝ P : Set (ι → ℝ)) ∧
    ∀ x : Fin d → ℝ, (∃ z : ι → ℤ, ψ x = intVec z) ↔ ∃ y : Fin d → ℤ, x = intVec y

open Classical in
/-- The relative volume `ν(P) = vol(φ(P))` of `P`, computed through a lattice chart `ψ = φ⁻¹`
chosen among those of dimension `dim P` (`0` when there is none) (p. 569). A nonempty integral
polytope has a lattice chart, and every lattice chart gives the same value. -/
@[enumerative_combinatorics "def_4_6_p569_relative_volume"]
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
@[enumerative_combinatorics "def_4_7_p573_digraph"]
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
@[enumerative_combinatorics "def_4_7_p573_walk"]
def IsWalk {n : ℕ} (u v : V) (γ : Fin n → E) : Prop :=
  ∃ x : Fin (n + 1) → V, x 0 = u ∧ x (Fin.last n) = v ∧
    ∀ i : Fin n, D.init (γ i) = x i.castSucc ∧ D.fin (γ i) = x i.succ

/-- The walks of length `n` from `u` to `v` (p. 573). -/
@[enumerative_combinatorics "def_4_7_p573_walk"]
noncomputable def walks [Fintype E] (n : ℕ) (u v : V) : Finset (Fin n → E) := by
  classical exact univ.filter fun γ => D.IsWalk u v γ

/-- `A_ij(n)`: the sum of the weights `w(Γ) = w(e₁) ⋯ w(eₙ)` of the walks `Γ` of length `n`
from `u` to `v` (p. 573). -/
@[enumerative_combinatorics "def_4_7_p573_walk_weight"]
noncomputable def walkWeight [Fintype E] [CommSemiring R] (w : E → R) (n : ℕ) (u v : V) : R :=
  ∑ γ ∈ D.walks n u v, ∏ i, w (γ i)

/-- The adjacency matrix of `D` with respect to the weight `w`: its `(u, v)` entry is the sum of
the weights of the edges from `u` to `v` (p. 573). -/
@[enumerative_combinatorics "def_4_7_p573_adjacency"]
noncomputable def adjMatrix [Fintype E] [CommSemiring R] (w : E → R) : Matrix V V R :=
  fun u v => by classical exact ∑ e ∈ univ.filter (fun e => D.init e = u ∧ D.fin e = v), w e

/-- `F_ij(D, λ) = ∑_{n ≥ 0} A_ij(n) λⁿ` (p. 574). -/
@[enumerative_combinatorics "def_4_7_p574_walk_gf"]
noncomputable def walkGF [Fintype E] [CommSemiring R] (w : E → R) (u v : V) : PowerSeries R :=
  PowerSeries.mk fun n => D.walkWeight w n u v

/-- `C_D(n)`: the sum of the weights of the closed walks of length `n`, over all base vertices
(p. 574). -/
@[enumerative_combinatorics "def_4_7_p574_closed_walks"]
noncomputable def closedWalkWeight [Fintype V] [Fintype E] [CommSemiring R] (w : E → R)
    (n : ℕ) : R :=
  ∑ v, D.walkWeight w n v v

end FinDigraph

/-- The word `u` is a factor of the word `a = a₁ ⋯ aₙ` (p. 578): `a = x u y` for some words
`x, y`, i.e. `u` is a block of consecutive letters of `a`. -/
@[enumerative_combinatorics "def_4_7_p578_factor"]
def IsFactor {S : Type*} {n : ℕ} (u : List S) (a : Fin n → S) : Prop :=
  u <:+: List.ofFn a

/-- The word `u` is a cyclic factor of `a = a₁ ⋯ aₙ` (p. 578, "subscripts modulo `n`"): for some
`i`, `u_k = a_{i+k}` for all `k < ℓ(u)`, the subscripts read modulo `n`. The factor may wrap
around `a` more than once. -/
@[enumerative_combinatorics "def_4_7_p578_factor"]
def IsCyclicFactor {S : Type*} {n : ℕ} (u : List S) (a : Fin n → S) : Prop :=
  ∃ i : Fin n, ∀ (k : ℕ) (hk : k < u.length), u[k] = a ⟨(i + k) % n, Nat.mod_lt _ i.pos⟩

/-- `f(n)`: the number of words `a ∈ Sⁿ` with no factor in `F` (p. 578). -/
@[enumerative_combinatorics "def_4_7_p578_avoid_counts"]
noncomputable def numAvoidingWords (S : Type*) [Fintype S] (F : Finset (List S)) (n : ℕ) : ℕ := by
  classical exact #(univ.filter fun a : Fin n → S => ∀ u ∈ F, ¬ IsFactor u a)

/-- `g(n)`: the number of words `a ∈ Sⁿ` with no cyclic factor in `F` (p. 578). -/
@[enumerative_combinatorics "def_4_7_p578_avoid_counts"]
noncomputable def numCyclicAvoidingWords (S : Type*) [Fintype S] (F : Finset (List S)) (n : ℕ) :
    ℕ := by
  classical exact #(univ.filter fun a : Fin n → S => ∀ u ∈ F, ¬ IsCyclicFactor u a)

/-- `f_S(n)`: the number of permutations `w ∈ 𝔖ₙ` with `w_i - i ∈ S` for all `i` (p. 580). -/
@[enumerative_combinatorics "def_4_7_p580_band_perms"]
noncomputable def numBandPerms (S : Finset ℤ) (n : ℕ) : ℕ := by
  classical exact #(univ.filter fun w : Equiv.Perm (Fin n) => ∀ i, ((w i : ℤ) - i) ∈ S)

/-- `g_S(n)`: the number of permutations `w ∈ 𝔖ₙ` such that for every `i` some `j ∈ S` has
`w_i - i ≡ j (mod n)` (p. 580). -/
@[enumerative_combinatorics "def_4_7_p580_band_perms"]
noncomputable def numCyclicBandPerms (S : Finset ℤ) (n : ℕ) : ℕ := by
  classical exact
    #(univ.filter fun w : Equiv.Perm (Fin n) => ∀ i, ∃ j ∈ S, (w i : ℤ) - i ≡ j [ZMOD n])

/-- The sequence `g` agrees for all large `n` with the coefficients of `-λ Q'(λ) / Q(λ)` for some
`Q ∈ ℚ[λ]` with `Q(0) = 1`: there is `c` with `∑ c(n) λⁿ · Q = -λ Q'` and `c(n) = g(n)` for `n`
large (the reading of "suitably interpreting `g(n)` for small `n`", p. 580). -/
@[enumerative_combinatorics "def_4_7_p580_eventually_log_deriv"]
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
@[enumerative_combinatorics "def_4_7_p581_weight_gf"]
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
@[enumerative_combinatorics "def_4_7_p581_very_pure"]
def IsVeryPure (B : Language α) : Prop :=
  InformationTheory.UniquelyDecodable (B : Set (List α)) ∧ HasUCF B

/-- The set of all `A*`-conjugates (cyclic shifts) of the words of `C` (p. 583); as a set, each
conjugate is counted once, which is the book's "distinct `A*`-conjugates". -/
@[enumerative_combinatorics "def_4_7_p583_conjugate"]
def rotClosure (C : Language α) : Language α :=
  {v | ∃ u ∈ C, u ~r v}

/-- `B̃(λ) = ∑_{n ≥ 1} g(n) λⁿ`, where `g(n) = ∑ w(u)` over the distinct `A*`-conjugates `u` of the
words of `B*` of length `n` (p. 583). -/
@[enumerative_combinatorics "def_4_7_p583_circ_gf"]
noncomputable def circGF [Fintype α] (w : α → R) (B : Language α) : PowerSeries R :=
  wordGF w (rotClosure B∗ \ {[]})

end FreeMonoids

section Compositions

variable {R : Type*} [CommRing R]

/-- The series `∑_{n ≥ 1} g(n) xⁿ` of a function `g` on the positive integers (its value at `0` is
not used); this is the book's `F_i(x) = ∑_{n ≥ 1} f_i(n) xⁿ` and `F(x) = ∑_{n ≥ 1} f(n) xⁿ`
(p. 593). -/
@[enumerative_combinatorics "def_4_7_p593_pos_series"]
noncomputable def posSeries (g : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 0 else g n

/-- The sum (4.47) (p. 592): for `f₁, …, f_k`, written `f i` with `i : Fin k` (so `f i` is the
book's `f_{i+1}`), `f(n)` is the sum over all compositions `n₁ + ⋯ + n_{s+k-1} = n` with `s ≥ 0`
of `∏_{j=1}^{s} (f₁(n_j) + f₂(n_{j+1}) + ⋯ + f_k(n_{j+k-1}))`, the term with `s = 0` being `1`. -/
@[enumerative_combinatorics "def_4_7_p592_composition_sum"]
def compositionSum {k : ℕ} (f : Fin k → ℕ → R) (n : ℕ) : R :=
  ∑ c : Composition n with k - 1 ≤ c.length,
    ∏ j ∈ range (c.length - (k - 1)), ∑ i : Fin k, f i (c.blocks.getD (j + i) 0)

/-- The generating function `F(x) = ∑_{n ≥ 1} f(n) xⁿ` of the sum (4.47) (p. 593). -/
@[enumerative_combinatorics "def_4_7_p593_gf"]
noncomputable def compositionGF {k : ℕ} (f : Fin k → ℕ → R) : PowerSeries R :=
  posSeries (compositionSum f)

/-- The Hadamard product `F_{i₁} ∗ ⋯ ∗ F_{i_r}` of the series `F i`, `i ∈ I`, in the convention
of Proposition 4.7.20 that the empty product is `J = x / (1 - x)`: the coefficient of `x^m` is
`∏_{i ∈ I} [x^m] F i` for `m ≥ 1`, and the constant coefficient is `0` (p. 594). -/
@[enumerative_combinatorics "def_4_7_p594_hadamard_finset"]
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
@[enumerative_combinatorics "def_4_7_p594_composition_matrix"]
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
@[enumerative_combinatorics "def_1_1_10_binomial_power"]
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
@[enumerative_combinatorics "def_5_1_p3_partition_lattice"]
abbrev SetPartitionLattice (n : ℕ) : Type := Finpartition (univ : Finset (Fin n))

/-! ### The series `∑ f(n) xⁿ / n` (Sections 5.1, 5.5) -/

/-- `∑_{n ≥ 1} f(n) xⁿ / n` (EC2 p. 6, Corollaries 5.1.8 and 5.1.9). The coefficient of `x⁰` is
`0` whatever `f 0` is. -/
@[enumerative_combinatorics "def_5_1_p6_cycle_series"]
noncomputable def cycleSeries {K : Type*} [CommRing K] [Algebra ℚ K] (f : ℕ → K) :
    PowerSeries K :=
  PowerSeries.mk fun n => algebraMap ℚ K (n : ℚ)⁻¹ * f n

/-! ### Composition of power series (Sections 5.1-5.4) -/

/-- `g` is a compositional inverse of `f`: both have zero constant term and
`f(g(x)) = g(f(x)) = x` (EC2 p. 14, Example 5.2.5; recalled p. 36). -/
@[enumerative_combinatorics "def_5_2_p14_compositional_inverse"]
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
@[enumerative_combinatorics "def_5_1_p1_subset_convolution"]
def subsetConvolution (f g : ℕ → K) (n : ℕ) : K :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset, f #S * g (n - #S)

/-- Proposition 5.1.3's `h`: `∑ f_1(#T_1) ⋯ f_k(#T_k)` over the weak ordered partitions
`(T_1, …, T_k)` of `[n]`, a weak ordered partition being the map sending each element to the
index of its block. -/
@[enumerative_combinatorics "def_5_1_p2_ordered_partition_sum"]
def orderedPartitionSum {k : ℕ} (f : Fin k → ℕ → K) (n : ℕ) : K :=
  ∑ c : Fin n → Fin k, ∏ i, f i #{x | c x = i}

/-- (5.3): `∑_{π = {B_1, …, B_k} ∈ Π(S)} f(#B_1) ⋯ f(#B_k) g(k)`, for any finite set `S`. At
`S = ∅` it is `g 0` (one partition, with no blocks). -/
@[enumerative_combinatorics "def_5_1_p3_partition_sum"]
noncomputable def partitionSum {α : Type*} [DecidableEq α] (f g : ℕ → K) (S : Finset α) : K :=
  ∑ π : Finpartition S, (∏ B ∈ π.parts, f #B) * g #π.parts

/-- (5.10): `∑_{π ∈ 𝔖(α)} f(#C_1) ⋯ f(#C_k) g(k)` over the permutations of `α`, `C_1, …, C_k`
the cycles of `π` (fixed points included). -/
@[enumerative_combinatorics "def_5_1_p6_permutation_sum"]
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
@[enumerative_combinatorics "def_5_1_p7_induced_block_partition"]
noncomputable def inducedBlockPartition (σ π τ : Finpartition S) (B : π.parts) :
    Finpartition (univ : Finset {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}}) :=
  Finpartition.ofSetoid (Setoid.ker fun C : {C // C ∈ {C ∈ σ.parts | C ⊆ (B : Finset α)}} =>
    {D ∈ τ.parts | C.1 ⊆ D})

end InducedBlockPartition

/-! #### Multiplicative functions on `Π = (Π_1, Π_2, …)` (pp. 7-8) -/

section Multiplicative

/-- A sequence `F = (F_1, F_2, …)` with `F_n` in the incidence algebra `I(Π_n, K)`, indexed by all
`n : ℕ` (`Π_0` is a point). It is a ring under componentwise convolution, (5.12). -/
@[enumerative_combinatorics "def_5_1_p7_partition_incidence"]
abbrev PartitionIncidence (K : Type*) [CommRing K] : Type _ :=
  ∀ n : ℕ, IncidenceAlgebra K (SetPartitionLattice n)

variable {K : Type*} [CommRing K]

/-- `F` is multiplicative with function `f`: for `σ ≤ π` in `Π_n`,
`F_n(σ, π) = ∏_{B ∈ π} f(#{C ∈ σ : C ⊆ B})`, i.e. `f(1)^{a_1} ⋯ f(n)^{a_n}` with `a_i` the number
of blocks of `π` that are unions of exactly `i` blocks of `σ` (p. 7). -/
@[enumerative_combinatorics "def_5_1_p7_multiplicative_with"]
def IsPartitionMultiplicativeWith (F : PartitionIncidence K) (f : ℕ → K) : Prop :=
  ∀ n (σ π : SetPartitionLattice n), σ ≤ π →
    F n σ π = ∏ B ∈ π.parts, f #{C ∈ σ.parts | C ⊆ B}

/-- `F` is a multiplicative function on `Π` (p. 7). -/
@[enumerative_combinatorics "def_5_1_p7_multiplicative"]
def IsPartitionMultiplicative (F : PartitionIncidence K) : Prop :=
  ∃ f, IsPartitionMultiplicativeWith F f

/-- `M(Π) = M(Π, K)`: the set of multiplicative functions on `Π` (p. 8). -/
@[enumerative_combinatorics "def_5_1_p8_monoid"]
def multiplicativeFunctions (K : Type*) [CommRing K] : Set (PartitionIncidence K) :=
  {F | IsPartitionMultiplicative F}

/-- The map `φ` of Theorem 5.1.11: `φ(F) = ∑_{n ≥ 1} F_n(0̂, 1̂) xⁿ / n!` (p. 8). -/
@[enumerative_combinatorics "def_5_1_p8_phi"]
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
@[enumerative_combinatorics "def_5_3_p23_planted_forest"]
structure PlantedForest (V : Type*) where
  /-- The predecessor of a vertex, `none` for a root. -/
  parent : V → Option V
  exists_iterate_eq_none : ∀ v, ∃ j, (fun o => o.bind parent)^[j] (some v) = none

/-- Two planted forests with the same predecessor map are equal. -/
@[ext]
theorem PlantedForest.ext {V : Type*} {x y : PlantedForest V} (parent : x.parent = y.parent) :
    x = y := by
  cases x
  cases y
  cases parent
  rfl

namespace PlantedForest

variable {V : Type*}

instance [Finite V] : Finite (PlantedForest V) :=
  Finite.of_injective PlantedForest.parent fun _ _ h => PlantedForest.ext h

noncomputable instance [Finite V] : Fintype (PlantedForest V) := Fintype.ofFinite _

variable [Fintype V] [DecidableEq V]

/-- The roots `{v ∈ V : π(v) = ⊥}` of a planted forest (p. 23). -/
@[enumerative_combinatorics "def_5_3_p23_roots"]
def roots (σ : PlantedForest V) : Finset V :=
  univ.filter fun v => σ.parent v = none

/-- The successors (children) `{u ∈ V : π(u) = v}` of a vertex `v` (p. 29). -/
def children (σ : PlantedForest V) (v : V) : Finset V :=
  univ.filter fun u => σ.parent u = some v

/-- The degree `deg_σ v` of `v`, its number of successors (p. 29); `v` is an endpoint iff
`deg_σ v = 0`, and for `V = [n]` the ordered degree sequence `Δ(σ)` is the function
`σ.numChildren`. -/
@[enumerative_combinatorics "def_5_3_p29_degree"]
def numChildren (σ : PlantedForest V) (v : V) : ℕ :=
  #(σ.children v)

/-- `rᵢ(σ)`, the number of vertices of degree `i` (p. 30); `type σ = (r₀(σ), r₁(σ), …)`. -/
@[enumerative_combinatorics "def_5_3_p30_type"]
def typeCount (σ : PlantedForest V) (i : ℕ) : ℕ :=
  #(univ.filter fun v => σ.numChildren v = i)

end PlantedForest

/-- `p_k(n)`, the number of planted forests on `[n]` with `k` components (p. 23). -/
@[enumerative_combinatorics "def_5_3_p23_forest_counts"]
noncomputable def numPlantedForests (k n : ℕ) : ℕ :=
  #(univ.filter fun σ : PlantedForest (Fin n) => #σ.roots = k)

/-- `r(n) = p₁(n)`, the number of rooted trees on `[n]` (p. 23). -/
@[enumerative_combinatorics "def_5_3_p23_rooted_tree_count"]
noncomputable def numRootedTrees (n : ℕ) : ℕ :=
  numPlantedForests 1 n

/-- `p_S(n)`, the number of planted forests on `[n]` with root set `S` (p. 23). -/
@[enumerative_combinatorics "def_5_3_p23_root_set_count"]
noncomputable def numPlantedForestsWithRoots (n : ℕ) (S : Finset (Fin n)) : ℕ :=
  #(univ.filter fun σ : PlantedForest (Fin n) => σ.roots = S)

open Classical in
/-- `t(n)`, the number of free trees on `[n]`, i.e. of simple graphs on `[n]` that are trees
(p. 24). -/
@[enumerative_combinatorics "def_5_3_p24_tree_counts"]
noncomputable def numFreeTrees (n : ℕ) : ℕ :=
  #(univ.filter fun G : SimpleGraph (Fin n) => G.IsTree)

/-- `p(n)`, the number of planted forests on `[n]` (p. 24). -/
@[enumerative_combinatorics "def_5_3_p24_planted_forest_count"]
noncomputable def numAllPlantedForests (n : ℕ) : ℕ :=
  Fintype.card (PlantedForest (Fin n))

/-- `R(x) = ∑_{n ≥ 0} r(n) xⁿ / n!` in `K[[x]]` (p. 23). -/
@[enumerative_combinatorics "def_5_3_p23_rooted_egf"]
noncomputable def rootedTreeEGF (K : Type*) [CommRing K] [Algebra ℚ K] : PowerSeries K :=
  egf fun n => (numRootedTrees n : K)

/-- The weight `φ(w₁ ⋯ w_j) = ∑ φ(wᵢ)` of a word, `φ(xᵢ) = i - 1` (p. 31). -/
@[enumerative_combinatorics "def_5_3_p31_luk_weight"]
def lukWeight (w : List ℕ) : ℤ :=
  (w.map fun i => (i : ℤ) - 1).sum

/-- The Łukasiewicz words `𝓑` (5.50): `φ(w) = -1`, and `φ(u) ≥ 0` whenever `w = uv` with
`v ≠ 1`. The monoid `𝓑*` is `lukasiewicz∗`. -/
@[enumerative_combinatorics "def_5_3_p31_lukasiewicz"]
def lukasiewicz : Language ℕ :=
  {w | lukWeight w = -1 ∧ ∀ u v, w = u ++ v → v ≠ [] → 0 ≤ lukWeight u}

/-- Plane trees (p. 30): `node [τ₁, …, τ_j]` is a root whose subtrees, in order, are `τ₁, …, τ_j`.
-/
@[enumerative_combinatorics "def_5_3_p30_plane_forest"]
inductive PlaneTree : Type
  | node : List PlaneTree → PlaneTree

/-- A plane forest: a finite sequence of plane trees, its components (p. 30). -/
abbrev PlaneForest : Type := List PlaneTree

mutual

/-- The number of vertices of a plane tree. -/
def PlaneTree.numVertices : PlaneTree → ℕ
  | .node ts => 1 + PlaneTree.forestNumVertices ts

/-- The number of vertices `N(τ₁, …, τ_k) = ∑ N(τᵢ)` of a plane forest (p. 30). -/
@[enumerative_combinatorics "def_5_3_p30_plane_num_vertices"]
def PlaneTree.forestNumVertices : PlaneForest → ℕ
  | [] => 0
  | t :: ts => t.numVertices + PlaneTree.forestNumVertices ts

end

mutual

/-- `rᵢ` of a plane tree, the number of its vertices of degree `i`. -/
def PlaneTree.typeCount (i : ℕ) : PlaneTree → ℕ
  | .node ts => (if ts.length = i then 1 else 0) + PlaneTree.forestTypeCount i ts

/-- `rᵢ` of a plane forest (p. 30), the number of its vertices of degree `i`. -/
@[enumerative_combinatorics "def_5_3_p30_plane_type"]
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
@[enumerative_combinatorics "def_5_3_p34_word"]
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
@[enumerative_combinatorics "def_5_4_p42_laurent_subst"]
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
@[enumerative_combinatorics "def_5_5_1"]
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
@[enumerative_combinatorics "def_5_5_p45_denominator"]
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
@[enumerative_combinatorics "def_5_5_p45_type"]
noncomputable def expType {n : ℕ} (π : Q n) : Nat.Partition n :=
  if h : ∃ μ, IsRealizedType π μ then Classical.choose h else Nat.Partition.indiscrete n

/-- `|π|`, the number of parts of the type of `π` (p. 45). -/
@[enumerative_combinatorics "def_5_5_p45_abs"]
noncomputable def expRank {n : ℕ} (π : Q n) : ℕ := (expType π).parts.card

variable (Q)

/-- The generating function `∑_{n ≥ 0} a(n) xⁿ / (n! M(n))` (Theorem 5.5.4, p. 47). -/
@[enumerative_combinatorics "def_5_5_p47_denom_egf"]
noncomputable def denomEGF {K : Type*} [CommRing K] [Algebra ℚ K] (a : ℕ → K) : PowerSeries K :=
  PowerSeries.mk fun n => algebraMap ℚ K ((n.factorial * denomSeq Q n : ℚ)⁻¹) * a n

end ExponentialStructure

/-! #### `r`-partitions (Example 5.5.2(d)) -/

section RPartitions

variable {r : ℕ} {α : Type*} [DecidableEq α]

/-- The `j`-th slice `C_j = {x | (j, x) ∈ C}` of a set `C` of pairs (p. 46). -/
@[enumerative_combinatorics "def_5_5_p46_slice"]
def pairSlice (C : Finset (Fin r × α)) (j : Fin r) : Finset α :=
  (C.filter fun x => x.1 = j).image Prod.snd

/-- A partition of `X ⊆ [r] × S` is balanced: all slices of each block have the same size. -/
def IsBalanced {X : Finset (Fin r × α)} (σ : Finpartition X) : Prop :=
  ∀ C ∈ σ.parts, ∀ j j' : Fin r, #(pairSlice C j) = #(pairSlice C j')

variable (r) in
/-- `Bal(X)`: the balanced partitions of `X ⊆ [r] × S`, ordered by refinement (p. 46). -/
@[enumerative_combinatorics "def_5_5_p46_balanced_partition"]
def BalancedPartition (X : Finset (Fin r × α)) : Type _ := {σ : Finpartition X // IsBalanced σ}

instance (X : Finset (Fin r × α)) : PartialOrder (BalancedPartition r X) :=
  Subtype.partialOrder _

variable (r α) in
/-- The `r`-partitions of `α` (Example 5.5.2(d), p. 46): the balanced partitions of `[r] × α`.
The book's `r`-tuple of blocks `(B₁, …, B_r)` is the block `⋃ⱼ {j} × Bⱼ`. -/
@[enumerative_combinatorics "def_5_5_p46_r_partition"]
abbrev RPartition [Fintype α] : Type _ := BalancedPartition r (univ : Finset (Fin r × α))

/-- The `j`-th slice partition `π_j = {B_j | B ∈ π}` of an `r`-partition (p. 46). -/
@[enumerative_combinatorics "def_5_5_p46_slice_partition"]
def RPartition.slicePartition [Fintype α] (π : RPartition r α) (j : Fin r) : Finset (Finset α) :=
  π.1.parts.image fun B => pairSlice B j

end RPartitions

/-! #### Matrices with equal line sums (pp. 51-53) -/

section LineSumMatrices

open Classical in
/-- `𝓜(n, r)`, the finite set of `n × n` matrices over `ℕ` with every line sum `r` (p. 51). -/
@[enumerative_combinatorics "def_5_5_p51_line_sum_matrices"]
noncomputable def lineSumMatrices (n r : ℕ) : Finset (Matrix (Fin n) (Fin n) ℕ) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => range (r + 1)).filter (IsMagicSquare r ·)

/-- `(S, T)` is a component of `A` for the line sum `r` (p. 51): `S, T` nonempty, `#S = #T`, and
every row and column of the submatrix `A(S, T)` sums to `r`. -/
@[enumerative_combinatorics "def_5_5_p51_component"]
def IsLineSumComponent {n : ℕ} (r : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) (S T : Finset (Fin n)) :
    Prop :=
  S.Nonempty ∧ T.Nonempty ∧ #S = #T ∧ (∀ i ∈ S, ∑ j ∈ T, A i j = r) ∧
    ∀ j ∈ T, ∑ i ∈ S, A i j = r

/-- `(S, T)` is an irreducible component of `A`: a component containing no other component
(p. 51). `A` is irreducible when `(univ, univ)` is an irreducible component. -/
@[enumerative_combinatorics "def_5_5_p51_irreducible"]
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
@[enumerative_combinatorics "def_5_5_p51_irr_counts"]
noncomputable def numByIrreducibleType (n r : ℕ) (a : Fin n → ℕ) : ℕ :=
  #{A ∈ lineSumMatrices n r |
    ∀ i : Fin n, #{p ∈ irreducibleComponents r A | #p.1 = i.1 + 1} = a i}

open Classical in
/-- `f_r(n)`: the number of irreducible `A ∈ 𝓜(n, r)` (Proposition 5.5.8, p. 51). -/
@[enumerative_combinatorics "def_5_5_p51_num_irreducible"]
noncomputable def numIrreducible (n r : ℕ) : ℕ :=
  #{A ∈ lineSumMatrices n r | IsIrreducibleComponent r A univ univ}

open Classical in
/-- `H*(n, r)`: the number of `A ∈ 𝓜(n, r)` with no entry equal to `r` (Corollary 5.5.9(b)). -/
@[enumerative_combinatorics "def_5_5_p52_no_entry_r"]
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
@[enumerative_combinatorics "def_5_6_p54_degrees"]
noncomputable def outdeg [Fintype E] (v : V) : ℕ := by
  classical exact #(univ.filter fun e => D.init e = v)

/-- `indeg v`: the number of edges with final vertex `v` (p. 54). -/
@[enumerative_combinatorics "def_5_6_p54_degrees"]
noncomputable def indeg [Fintype E] (v : V) : ℕ := by
  classical exact #(univ.filter fun e => D.fin e = v)

/-- `D` is balanced: `indeg v = outdeg v` for every vertex `v` (p. 54). -/
@[enumerative_combinatorics "def_5_6_p54_balanced"]
def IsBalanced [Fintype E] : Prop := ∀ v, D.indeg v = D.outdeg v

/-- The vertex `v` is isolated: it is an endpoint of no edge, loops included (p. 54). -/
@[enumerative_combinatorics "def_5_6_p54_isolated"]
def IsIsolated (v : V) : Prop := ∀ e, D.init e ≠ v ∧ D.fin e ≠ v

/-- `D` is connected (p. 54): connected as an undirected graph, that is, the simple graph on `V`
in which `u ≠ v` are adjacent when some edge goes from `u` to `v` or from `v` to `u` is
connected. Like Mathlib's `SimpleGraph.Connected`, this includes `Nonempty V`. -/
@[enumerative_combinatorics "def_5_6_p54_connected"]
def Connected : Prop :=
  (SimpleGraph.fromRel fun u v => ∃ e, D.init e = u ∧ D.fin e = v).Connected

/-- A tour (p. 54): a nonempty list `e₁, …, e_r` of DISTINCT edges with `fin eᵢ = init eᵢ₊₁`
for `i < r` and `fin e_r = init e₁`. -/
@[enumerative_combinatorics "def_5_6_p54_tour"]
def IsTour (l : List E) : Prop :=
  ∃ h : l ≠ [], l.Nodup ∧ l.IsChain (fun a b => D.fin a = D.init b) ∧
    D.fin (l.getLast h) = D.init (l.head h)

/-- An Eulerian tour: a tour in which every edge of `D` occurs (p. 54). -/
@[enumerative_combinatorics "def_5_6_p54_eulerian_tour"]
def IsEulerianTour (l : List E) : Prop := D.IsTour l ∧ ∀ e, e ∈ l

/-- An Eulerian digraph: no vertex is isolated and there is an Eulerian tour (p. 54). -/
@[enumerative_combinatorics "def_5_6_p54_eulerian_digraph"]
def IsEulerian : Prop := (∀ v, ¬ D.IsIsolated v) ∧ ∃ l, D.IsEulerianTour l

/-- `T ⊆ E` is an oriented spanning subtree of `D` with root `v` (pp. 55-56): from every vertex
`u` there is EXACTLY ONE walk to `v`, of any length (the empty walk when `u = v`), all of whose
edges lie in `T`. -/
@[enumerative_combinatorics "def_5_6_p55_oriented_tree"]
def IsOrientedTree (T : Finset E) (v : V) : Prop :=
  ∀ u, ∃! p : Σ n, Fin n → E, D.IsWalk u v p.2 ∧ ∀ i, p.2 i ∈ T

/-- `τ(D, v)`: the number of oriented spanning subtrees of `D` with root `v` (p. 56). -/
@[enumerative_combinatorics "def_5_6_p56_tau"]
noncomputable def numOrientedTrees [Fintype E] (v : V) : ℕ := by
  classical exact #(univ.filter fun T : Finset E => D.IsOrientedTree T v)

/-- `ε(D, e)`: the number of Eulerian tours of `D` whose first edge is `e` (p. 56). -/
@[enumerative_combinatorics "def_5_6_p56_epsilon"]
noncomputable def numEulerianTours (e : E) : ℕ :=
  Set.ncard {l : List E | D.IsEulerianTour l ∧ l.head? = some e}

/-- `m_ij`: the number of edges from `i` to `j` (p. 57). -/
@[enumerative_combinatorics "def_5_6_p57_laplacian"]
noncomputable def numEdges [Fintype E] (i j : V) : ℕ := by
  classical exact #(univ.filter fun e => D.init e = i ∧ D.fin e = j)

/-- The Laplacian `L(D)` (p. 57): `L_ij = -m_ij` for `i ≠ j` and `L_ii = outdeg i - m_ii`. -/
@[enumerative_combinatorics "def_5_6_p57_laplacian"]
noncomputable def lapMatrix (R : Type*) [AddGroupWithOne R] [Fintype E] [DecidableEq V] :
    Matrix V V R :=
  fun i j => if i = j then (D.outdeg i : R) - D.numEdges i i else -(D.numEdges i j : R)

/-- `D` has no loops (p. 58). -/
@[enumerative_combinatorics "def_5_6_p58_loopless"]
def IsLoopless : Prop := ∀ e, D.init e ≠ D.fin e

/-- The reduced Laplacian `L₀(D, v)` (p. 58): `L(D)` with the row and the column of `v` deleted,
indexed by the vertices `u ≠ v`. -/
@[enumerative_combinatorics "def_5_6_p58_reduced_lap"]
noncomputable def reducedLap (R : Type*) [AddGroupWithOne R] [Fintype E] [DecidableEq V] (v : V) :
    Matrix {u // u ≠ v} {u // u ≠ v} R :=
  (D.lapMatrix R).submatrix Subtype.val Subtype.val

end FinDigraph

/-- The eigenvalues of a complex square matrix, with multiplicity (p. 58): the multiset of roots
of its characteristic polynomial. -/
@[enumerative_combinatorics "not_5_6_p58_eigenvalues"]
noncomputable def complexEigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : Multiset ℂ :=
  M.charpoly.roots

/-- A finite undirected graph `G = (V, E, φ)` (p. 60, EC1 Appendix): `φ(e)` is the 2-element
multiset of endpoints of `e`; loops and multiple edges are allowed. -/
@[enumerative_combinatorics "def_5_6_p60_graph"]
structure FinGraph (V E : Type*) where
  /-- The endpoints of an edge. -/
  ends : E → Sym2 V

namespace FinGraph

variable {V E : Type*} (G : FinGraph V E)

/-- `G` has no loops (p. 60). -/
@[enumerative_combinatorics "def_5_6_p60_loopless"]
def IsLoopless : Prop := ∀ e, ¬ (G.ends e).IsDiag

/-- `S_G(F)`: the simple graph on `V` in which `u ≠ w` are adjacent when some edge of `F` has
the ends `{u, w}` (p. 60). -/
@[enumerative_combinatorics "def_5_6_p60_edge_simple_graph"]
def edgeSimpleGraph (F : Set E) : SimpleGraph V := SimpleGraph.fromEdgeSet (G.ends '' F)

/-- `G` is connected: `S_G(E)` is connected (nonempty, any two vertices joined by a walk). -/
@[enumerative_combinatorics "def_5_6_p60_connected"]
def Connected : Prop := (G.edgeSimpleGraph Set.univ).Connected

/-- `deg x`: the number of edges incident to `x`, a loop counted once (p. 60). -/
@[enumerative_combinatorics "def_5_6_p60_degree"]
noncomputable def degree [Fintype E] (x : V) : ℕ := by
  classical exact #(univ.filter fun e => x ∈ G.ends e)

/-- `m_uw`: the number of edges with the ends `{u, w}` (p. 60). -/
@[enumerative_combinatorics "def_5_6_p60_multiplicity"]
noncomputable def numEdges [Fintype E] (u w : V) : ℕ := by
  classical exact #(univ.filter fun e => G.ends e = s(u, w))

/-- The Laplacian `L(G)` (p. 60): `L_uw = -m_uw` for `u ≠ w` and `L_uu = deg u - m_uu`. -/
@[enumerative_combinatorics "def_5_6_p60_graph_laplacian"]
noncomputable def lapMatrix (R : Type*) [AddGroupWithOne R] [Fintype E] [DecidableEq V] :
    Matrix V V R :=
  fun i j => if i = j then (G.degree i : R) - G.numEdges i i else -(G.numEdges i j : R)

/-- `T ⊆ E` is (the edge set of) a spanning tree of `G` (p. 60): no loop, no two parallel
edges, and `S_G(T)` is a tree on all of `V`. -/
@[enumerative_combinatorics "def_5_6_p60_spanning_tree"]
def IsSpanningTree (T : Finset E) : Prop :=
  (∀ e ∈ T, ¬ (G.ends e).IsDiag) ∧ Set.InjOn G.ends T ∧ (G.edgeSimpleGraph T).IsTree

/-- `c(G)`: the number of spanning trees, the complexity, of `G` (p. 60). -/
@[enumerative_combinatorics "def_5_6_p60_complexity"]
noncomputable def complexity [Fintype E] : ℕ := by
  classical exact #(univ.filter fun T : Finset E => G.IsSpanningTree T)

/-- The finite graph `G_H` of a simple graph `H`: its edges are the edges of `H`. -/
@[enumerative_combinatorics "def_5_6_p60_of_simple_graph"]
def ofSimpleGraph (H : SimpleGraph V) : FinGraph V H.edgeSet := ⟨Subtype.val⟩

end FinGraph

/-- `a` is a binary de Bruijn sequence of degree `n` (p. 62): `a` has length `2ⁿ`, and every
binary word `b` of length `n` occurs exactly once as a circular factor `a_i a_{i+1} ⋯ a_{i+n-1}`,
subscripts modulo `2ⁿ`. -/
@[enumerative_combinatorics "def_5_6_p62_de_bruijn_seq"]
def IsDeBruijnSeq (n : ℕ) (a : List Bool) : Prop :=
  a.length = 2 ^ n ∧ ∀ b : Fin n → Bool,
    ∃! i : Fin a.length, ∀ k : Fin n, a[(i.1 + k.1) % a.length]'(Nat.mod_lt _ i.pos) = b k

/-- The de Bruijn graph `D_n` (p. 63): vertices the binary words of length `n - 1`, edges the
binary words `a₁ ⋯ aₙ` of length `n`, from `a₁ ⋯ a_{n-1}` to `a₂ ⋯ aₙ`. -/
@[enumerative_combinatorics "def_5_6_p63_de_bruijn_graph"]
def deBruijnDigraph (n : ℕ) : FinDigraph (Fin (n - 1) → Bool) (Fin n → Bool) where
  init w i := w ⟨i, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩
  fin w i := w ⟨i + 1, Nat.add_lt_of_lt_sub i.2⟩

/-- `β(E)` (p. 63): the word of the last letters of the edge words `e₁, …, e_r` (for `n = 0`,
where an edge word is empty, the letter `false`). -/
@[enumerative_combinatorics "def_5_6_p63_beta"]
def deBruijnWordOfTour {n : ℕ} (l : List (Fin n → Bool)) : List Bool :=
  l.map fun w => (List.ofFn w).getLastD false

/-- `B₀(n)`: the number of de Bruijn sequences of degree `n` beginning with `n` zeros (p. 65). -/
@[enumerative_combinatorics "def_5_6_p65_de_bruijn_counts"]
noncomputable def numDeBruijnZero (n : ℕ) : ℕ :=
  Set.ncard {a : List Bool | IsDeBruijnSeq n a ∧ a.take n = List.replicate n false}

/-- `B(n)`: the number of de Bruijn sequences of degree `n` (p. 65). -/
@[enumerative_combinatorics "def_5_6_p65_de_bruijn_total"]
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
@[enumerative_combinatorics "def_6_1_1a"]
def IsAlgebraicSeries (η : K⟦X⟧) : Prop :=
  IsAlgebraic K[X] η

/-- The degree of an algebraic series `η`: the smallest positive integer `d` for which (6.2)
holds, i.e. the least positive `d` such that some nonzero `P ∈ K[x][y]` of degree at most `d` in
`y` has `P(x, η) = 0` (Definition 6.1.1). It is `0` when `η` is not algebraic. -/
@[enumerative_combinatorics "def_6_1_1b"]
noncomputable def algebraicDegree (η : K⟦X⟧) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ P : K[X][X], P ≠ 0 ∧ P.natDegree ≤ d ∧ aeval η P = 0}

end Algebraic

/-! ### Rational series in several variables and the diagonal (Section 6.3) -/

section Diagonal

/-- A power series `F ∈ K[[x₁, …, x_k]]` is rational if it lies in `K(x₁, …, x_k)`, i.e.
`F = P/Q` for polynomials `P`, `Q` with `Q ≠ 0`, written with the denominator cleared
(p. 179, "`F ∈ K[[s, t]] ∩ K(s, t)`"; p. 197, `K_rat[[X]] = K[[X]] ∩ K(X)`). -/
@[enumerative_combinatorics "def_6_3_p179_rational_mv_series"]
def IsRationalMvSeries {σ K : Type*} [Field K] (F : MvPowerSeries σ K) : Prop :=
  ∃ P Q : MvPolynomial σ K, Q ≠ 0 ∧ F * (Q : MvPowerSeries σ K) = P

/-- The diagonal `diag F = ∑ₙ f(n, n, …, n) xⁿ` of
`F = ∑ f(n₁, …, n_k) x₁^{n₁} ⋯ x_k^{n_k} ∈ K[[x₁, …, x_k]]` (Definition 6.3.1). -/
@[enumerative_combinatorics "def_6_3_1"]
noncomputable def diag {σ R : Type*} [CommSemiring R] [Finite σ] (F : MvPowerSeries σ R) :
    R⟦X⟧ :=
  PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => n) F

end Diagonal

/-! ### Formal series in noncommuting variables (Section 6.5) -/

/-- A formal series in the alphabet `X` over `K` is a function `S : X* → K` on the free monoid
`X*`, written `S = ∑_{w ∈ X*} ⟨S, w⟩ w`; `NCPowerSeries X K` is `K⟨⟨X⟩⟩` (Definition 6.5.1). -/
@[enumerative_combinatorics "def_6_5_1"]
def NCPowerSeries (X : Type*) (K : Type*) : Type _ := FreeMonoid X → K

namespace NCPowerSeries

open Finset Matrix

variable {X K : Type*}

/-- The `i`-th factorization `w = (w₁ ⋯ wᵢ)(wᵢ₊₁ ⋯ wₙ)` of a word. -/
def splitAt (w : FreeMonoid X) (i : Fin (w.length + 1)) : FreeMonoid X × FreeMonoid X :=
  (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i))

/-- Distinct cut positions give distinct factorizations of a word. -/
theorem splitAt_injective (w : FreeMonoid X) : Function.Injective (splitAt w) := by
  intro i j h
  have h1 := congrArg (fun p => (FreeMonoid.toList p.1).length) h
  simp only [splitAt, FreeMonoid.toList_ofList, List.length_take] at h1
  have hi := i.isLt
  have hj := j.isLt
  simp only [FreeMonoid.length] at hi hj
  ext
  omega

/-- The factorizations `w = uv` of a word `w`, a finite set with `|w| + 1` elements. -/
def splits (w : FreeMonoid X) : Finset (FreeMonoid X × FreeMonoid X) :=
  Finset.univ.map ⟨splitAt w, splitAt_injective w⟩

/-- A pair `(u, v)` is a factorization of `w` exactly when `u v = w`. -/
theorem mem_splits {w : FreeMonoid X} {p : FreeMonoid X × FreeMonoid X} :
    p ∈ splits w ↔ p.1 * p.2 = w := by
  constructor
  · intro hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hp
    change (splitAt w i).1 * (splitAt w i).2 = w
    exact congrArg FreeMonoid.ofList (List.take_append_drop _ _)
  · intro hp
    refine Finset.mem_map.mpr ⟨⟨p.1.length, ?_⟩, Finset.mem_univ _, ?_⟩
    · rw [← hp, FreeMonoid.length_mul]; omega
    · subst hp
      change splitAt (p.1 * p.2) _ = p
      ext <;> simp [splitAt, FreeMonoid.toList_mul, FreeMonoid.length]

/-- The empty word has the single factorization `1 = 1 · 1`. -/
theorem splits_one : splits (1 : FreeMonoid X) = {(1, 1)} := by
  ext p
  rw [mem_splits, Finset.mem_singleton]
  constructor
  · intro h
    have h' := congrArg FreeMonoid.toList h
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.append_eq_nil_iff] at h'
    exact Prod.ext h'.1 h'.2
  · rintro rfl
    exact one_mul 1

noncomputable section

section Semiring

variable [Semiring K]

/-- `⟨S, w⟩`, the coefficient of the word `w` in the series `S` (Definition 6.5.1). -/
def coeff (w : FreeMonoid X) (S : NCPowerSeries X K) : K := S w

omit [Semiring K] in
/-- Two series with the same coefficients are equal. -/
@[ext]
theorem ext {S T : NCPowerSeries X K} (h : ∀ w, coeff w S = coeff w T) : S = T :=
  funext h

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
    coeff w (S * T) = ∑ p ∈ splits w, coeff p.1 S * coeff p.2 T := rfl

/-- Coefficients are additive: `⟨S + T, w⟩ = ⟨S, w⟩ + ⟨T, w⟩`. -/
theorem coeff_add (S T : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (S + T) = coeff w S + coeff w T := rfl

/-- Every coefficient of the series `0` is `0`. -/
theorem coeff_zero (w : FreeMonoid X) : coeff w (0 : NCPowerSeries X K) = 0 := rfl

open Classical in
/-- The series `1` has coefficient `1` at the empty word and `0` at every other word. -/
theorem coeff_one (w : FreeMonoid X) :
    coeff w (1 : NCPowerSeries X K) = if w = 1 then 1 else 0 := rfl

/-- Multiplication of series is associative. -/
protected theorem mul_assoc (S T U : NCPowerSeries X K) : S * T * U = S * (T * U) := by
  ext w
  simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 * x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 * x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits] at h ⊢
    exact ⟨by rw [← mul_assoc, h.2, h.1], trivial⟩
  · rintro ⟨⟨a, r⟩, ⟨b, c⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits] at h ⊢
    exact ⟨by rw [mul_assoc, h.2, h.1], trivial⟩
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits] at h
    simp [h.2]
  · rintro ⟨⟨a, r⟩, ⟨b, c⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits] at h
    simp [h.2]
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ -
    simp [mul_assoc, coeff]

/-- The series `1` is a left identity for multiplication. -/
protected theorem one_mul (S : NCPowerSeries X K) : 1 * S = S := by
  ext w
  rw [coeff_mul, Finset.sum_eq_single (1, w)]
  · rw [coeff_one, if_pos rfl, one_mul]
  · rintro ⟨u, v⟩ h hne
    rw [mem_splits] at h
    rw [coeff_one, if_neg, zero_mul]
    rintro rfl
    simp only [one_mul] at h
    exact hne (by rw [h])
  · intro h
    exact absurd (mem_splits.mpr (one_mul w)) h

/-- The series `1` is a right identity for multiplication. -/
protected theorem mul_one (S : NCPowerSeries X K) : S * 1 = S := by
  ext w
  rw [coeff_mul, Finset.sum_eq_single (w, 1)]
  · rw [coeff_one, if_pos rfl, mul_one]
  · rintro ⟨u, v⟩ h hne
    rw [mem_splits] at h
    rw [coeff_one, if_neg, mul_zero]
    rintro rfl
    simp only [mul_one] at h
    exact hne (by rw [h])
  · intro h
    exact absurd (mem_splits.mpr (mul_one w)) h

/-- Multiplication distributes over addition from the left. -/
protected theorem mul_add (S T U : NCPowerSeries X K) : S * (T + U) = S * T + S * U := by
  ext w
  simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]

/-- Multiplication distributes over addition from the right. -/
protected theorem add_mul (S T U : NCPowerSeries X K) : (S + T) * U = S * U + T * U := by
  ext w
  simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]

/-- The series `0` times any series is `0`. -/
protected theorem zero_mul (S : NCPowerSeries X K) : 0 * S = 0 := by
  ext w
  simp [coeff_mul, coeff_zero]

/-- Any series times the series `0` is `0`. -/
protected theorem mul_zero (S : NCPowerSeries X K) : S * 0 = 0 := by
  ext w
  simp [coeff_mul, coeff_zero]

/-- `K⟨⟨X⟩⟩` is a (noncommutative) semiring under the sum and product of p. 196. -/
@[enumerative_combinatorics "def_6_5_p196_ring"]
instance : Semiring (NCPowerSeries X K) where
  mul_assoc := NCPowerSeries.mul_assoc
  one_mul := NCPowerSeries.one_mul
  mul_one := NCPowerSeries.mul_one
  zero_mul := NCPowerSeries.zero_mul
  mul_zero := NCPowerSeries.mul_zero
  left_distrib := NCPowerSeries.mul_add
  right_distrib := NCPowerSeries.add_mul

/-- The constant term `⟨S, 1⟩` of a series, a ring homomorphism `K⟨⟨X⟩⟩ → K` (p. 195). -/
@[enumerative_combinatorics "def_6_5_p195_monomial"]
def constantCoeff : NCPowerSeries X K →+* K where
  toFun S := coeff 1 S
  map_one' := if_pos rfl
  map_mul' S T := by
    rw [coeff_mul, splits_one, Finset.sum_singleton]
  map_zero' := rfl
  map_add' _ _ := rfl

open Classical in
/-- The monomial `u` of a word `u ∈ X*`: coefficient `1` at `u` and `0` elsewhere (p. 195). -/
@[enumerative_combinatorics "def_6_5_p195_monomial"]
def ofWord (u : FreeMonoid X) : NCPowerSeries X K := fun w => if w = u then 1 else 0

/-- The series `x` of a letter `x ∈ X` (p. 195). -/
@[enumerative_combinatorics "def_6_5_p195_monomial"]
def ofLetter (x : X) : NCPowerSeries X K := ofWord (FreeMonoid.of x)

end Semiring

section CommRing

variable [CommRing K]

instance : AddCommGroup (NCPowerSeries X K) :=
  inferInstanceAs (AddCommGroup (FreeMonoid X → K))

/-- `K⟨⟨X⟩⟩` is a ring (p. 195). -/
@[enumerative_combinatorics "def_6_5_p196_ring"]
instance : Ring (NCPowerSeries X K) :=
  { (inferInstance : Semiring (NCPowerSeries X K)),
    (inferInstance : AddCommGroup (NCPowerSeries X K)) with }

instance : Module K (NCPowerSeries X K) := inferInstanceAs (Module K (FreeMonoid X → K))

/-- Scalar multiplication acts on coefficients: `⟨c S, w⟩ = c ⟨S, w⟩`. -/
theorem coeff_smul (c : K) (S : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (c • S) = c * coeff w S := rfl

/-- `K⟨⟨X⟩⟩` is a `K`-algebra (p. 195). -/
@[enumerative_combinatorics "def_6_5_p196_ring"]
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
@[enumerative_combinatorics "def_6_5_2a"]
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
@[enumerative_combinatorics "def_6_5_2b"]
def ratSubalgebra : Subalgebra K (NCPowerSeries X K) :=
  sInf {A | polynomials ≤ A ∧ ∀ S ∈ A, ∀ h : IsUnit S,
    ((h.unit⁻¹ : (NCPowerSeries X K)ˣ) : NCPowerSeries X K) ∈ A}

/-- `S` is a rational series: `S ∈ K_rat⟨⟨X⟩⟩` (Definition 6.5.2(b)). -/
@[enumerative_combinatorics "def_6_5_2b"]
def IsRational (S : NCPowerSeries X K) : Prop := S ∈ ratSubalgebra

/-- `S` is recognizable if for some `n ≥ 1` there are a monoid homomorphism
`μ : X* → K^{n × n}`, a row vector `λ` and a column vector `γ` with `⟨S, w⟩ = λ μ(w) γ` for all
`w ∈ X⁺ = X* \ {1}` (Definition 6.5.3, (6.41)). -/
@[enumerative_combinatorics "def_6_5_3"]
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
@[enumerative_combinatorics "def_6_5_p197_abelianization"]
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
@[enumerative_combinatorics "def_6_1_p159_alg_series"]
noncomputable def algebraicSeries : Subring K⟦X⟧ :=
  (algebraicClosure (RatFunc K) (LaurentSeries K)).toSubfield.toSubring.comap
    (HahnSeries.ofPowerSeries ℤ K)

/-! ### Fractional (Puiseux) series -/

/-- The order embedding `ℤ → ℚ`, `n ↦ n / N`. -/
def intDivNat (N : ℕ+) : ℤ →+ ℚ :=
  (AddMonoidHom.mulRight ((N : ℚ)⁻¹)).comp (Int.castAddHom ℚ)

variable {K} in
/-- The map `n ↦ n / N` is injective. -/
theorem intDivNat_injective (N : ℕ+) : Function.Injective (intDivNat N) := by
  intro a b h
  simp only [intDivNat, AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom,
    AddMonoidHom.coe_mulRight] at h
  have hN : ((N : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast N.ne_zero)
  exact_mod_cast mul_right_cancel₀ hN h

variable {K} in
/-- The map `n ↦ n / N` preserves and reflects `≤`. -/
theorem intDivNat_le_iff (N : ℕ+) (a b : ℤ) : intDivNat N a ≤ intDivNat N b ↔ a ≤ b := by
  simp only [intDivNat, AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom,
    AddMonoidHom.coe_mulRight]
  have hN : (0 : ℚ) < (N : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast N.pos)
  rw [mul_le_mul_iff_of_pos_right hN]
  exact_mod_cast Iff.rfl

/-- The embedding `K((x)) → K((x^{1/N}))`, `∑ aₙ xⁿ ↦ ∑ aₙ x^{n/N}`, into the Hahn series
`HahnSeries ℚ K`. -/
noncomputable def laurentToRoot (N : ℕ+) : LaurentSeries K →+* HahnSeries ℚ K :=
  HahnSeries.embDomainRingHom (intDivNat N) (intDivNat_injective N) (intDivNat_le_iff N)

/-- The field `K^fra((x))` of fractional (Puiseux) series (p. 161): the series
`∑_{n ≥ n₀} aₙ x^{n/N}` with `N ∈ ℙ` depending on the series, i.e. the union of the images of
`K((x^{1/N}))`, `N ≥ 1`, in `HahnSeries ℚ K`. -/
@[enumerative_combinatorics "def_6_1_p161_puiseux"]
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
@[enumerative_combinatorics "def_6_1_p161_frac_power_series"]
def IsFracPowerSeries (η : PuiseuxSeries K) : Prop :=
  ∀ q ∈ (η : HahnSeries ℚ K).support, 0 ≤ q

/-! ### Conjugates -/

/-- The rescaling `∑ aₙ xⁿ ↦ ∑ cⁿ aₙ xⁿ` of a Laurent series; transported along
`laurentToPuiseux K d`, with `c = ζʲ`, it is `∑ aₙ x^{n/d} ↦ ∑ aₙ ζ^{jn} x^{n/d}` (pp. 162-163). -/
@[enumerative_combinatorics "def_6_1_p162_laurent_rescale"]
noncomputable def laurentRescale (c : K) (f : LaurentSeries K) : LaurentSeries K where
  coeff n := c ^ n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun _ hn => right_ne_zero_of_mul hn

/-- The conjugates of the roots of `P ∈ K((x))[y]` (p. 162): the multiset of roots of `P` in
`K^fra((x))`, with multiplicity. -/
@[enumerative_combinatorics "def_6_1_p162_conjugates"]
noncomputable def conjugates (P : (LaurentSeries K)[X]) : Multiset (PuiseuxSeries K) :=
  (P.map (algebraMap (LaurentSeries K) (PuiseuxSeries K))).roots

/-! ### Laurent series in several variables and `f(1, …, 1)` -/

variable (K) in
/-- The embedding `K(x)[x₁, …, x_k] → K(x)((x₁, …, x_k))` of polynomials into the Laurent series
in `x₁, …, x_k` with coefficients in `K(x)` (6.13), the latter being Mathlib's
`HahnSeries (Fin k → ℤ) (RatFunc K)`. -/
@[enumerative_combinatorics "def_6_1_p167_mv_laurent"]
noncomputable def mvPolynomialToLaurent (k : ℕ) :
    MvPolynomial (Fin k) (RatFunc K) →+* HahnSeries (Fin k → ℤ) (RatFunc K) :=
  MvPolynomial.eval₂Hom HahnSeries.C fun i => HahnSeries.single (Pi.single i 1) 1

/-- For `y = f(x₁, …, x_k) = ∑_α c_α(x) x₁^{α₁} ⋯ x_k^{α_k} ∈ K(x)((x₁, …, x_k))`, `f(1, …, 1)` is
well defined and equal to `z ∈ K((x))` (pp. 167-168) if `∑_α c_α(x)` converges to `z` in the
topology of Section 1.1: the family `(c_α)_α` of Laurent series is summable with sum `z`. -/
@[enumerative_combinatorics "def_6_1_p167_eval_one"]
def HasEvalOne {k : ℕ} (y : HahnSeries (Fin k → ℤ) (RatFunc K)) (z : LaurentSeries K) : Prop :=
  ∃ s : HahnSeries.SummableFamily ℤ K (Fin k → ℤ),
    (∀ α, s α = ((y.coeff α : RatFunc K) : LaurentSeries K)) ∧ s.hsum = z

end AlgebraicSeries

/-! ### Examples of algebraic series (Section 6.2) -/

section TreeSTrees

/-! ### Plane `S`-trees (pp. 168, 172) -/

/-- A plane `S`-tree (p. 168): a plane tree in which every vertex that is not an endpoint has its
degree (number of successors) in `S`; that is, no vertex has a degree `i ≥ 1` outside `S`. -/
@[enumerative_combinatorics "def_6_2_p168_plane_S_tree"]
def IsSTree (S : Set ℕ) (τ : PlaneTree) : Prop :=
  ∀ i, 1 ≤ i → i ∉ S → τ.typeCount i = 0

/-- The plane `S`-trees with `n` vertices and `m` endpoints (vertices of degree `0`): class (i) of
Proposition 6.2.1. -/
def sTrees (S : Set ℕ) (n m : ℕ) : Set PlaneTree :=
  {τ | IsSTree S τ ∧ τ.numVertices = n ∧ τ.typeCount 0 = m}

/-- `T_S(m, n)`, the number of plane `S`-trees with `n` vertices and `m` endpoints (p. 172). -/
@[enumerative_combinatorics "def_6_2_p172_tree_counts"]
noncomputable def numSTrees (S : Set ℕ) (m n : ℕ) : ℕ :=
  (sTrees S n m).ncard

/-- `T_S(n)`, the total number of plane `S`-trees with `n` vertices (p. 172). -/
@[enumerative_combinatorics "def_6_2_p172_vertex_counts"]
noncomputable def numSTreesOfVertices (S : Set ℕ) (n : ℕ) : ℕ :=
  {τ : PlaneTree | IsSTree S τ ∧ τ.numVertices = n}.ncard

/-! ### The classes (ii)-(v) of Proposition 6.2.1 (p. 169) -/

/-- Class (ii) of Proposition 6.2.1: the sequences `i₁ i₂ ⋯ i_{n-1}` with each `i_j + 1 ∈ S` or
`i_j = -1`, exactly `m - 1` indices `j` with `i_j = -1`, `i₁ + ⋯ + i_j ≥ 0` for all `j`, and
`i₁ + ⋯ + i_{n-1} = 0`. -/
@[enumerative_combinatorics "def_6_2_p169_step_seqs"]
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
@[enumerative_combinatorics "def_6_2_p169_bracketing"]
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
@[enumerative_combinatorics "def_6_2_p169_luk_paths"]
def lukPaths (S : Set ℕ) (n m : ℕ) : Set (List (ℤ × ℤ)) :=
  {p | (∀ s ∈ p, s.1 = 1 ∧ (s.2 = -1 ∨ ∃ k ∈ S, s.2 = (k : ℤ) - 1)) ∧
    p.count (1, -1) = m - 1 ∧ p.sum = ((n : ℤ) - 1, 0) ∧ ∀ j, 0 ≤ (p.take j).sum.2}

/-- Class (v) of Proposition 6.2.1: lattice paths, as lists of steps, from `(0, 0)` to
`(m - 1, m - 1)` with steps `(k, 0)`, `k + 1 ∈ S`, or `(0, 1)`, `n - 1` steps in all, never
passing above the line `x = y`. (The steps are axis-parallel, so it suffices that the lattice
points of the path lie on or below the line.) -/
@[enumerative_combinatorics "def_6_2_p169_diag_paths"]
def diagPaths (S : Set ℕ) (n m : ℕ) : Set (List (ℤ × ℤ)) :=
  {p | (∀ s ∈ p, s = (0, 1) ∨ ∃ k ∈ S, s = ((k : ℤ) - 1, 0)) ∧ p.length = n - 1 ∧
    p.sum = ((m : ℤ) - 1, (m : ℤ) - 1) ∧ ∀ j, (p.take j).sum.2 ≤ (p.take j).sum.1}

/-! ### Dissections of a convex polygon (class (vi) of Proposition 6.2.1, pp. 169-170) -/

/-- A diagonal `(i, j)` of the convex `(m + 1)`-gon with vertices `0, 1, …, m`: two vertices
`i < j ≤ m` that are not adjacent (`i + 1 < j` and `(i, j) ≠ (0, m)`). -/
@[enumerative_combinatorics "def_6_2_p169_polygon_diagonal"]
def IsPolygonDiagonal (m : ℕ) (d : ℕ × ℕ) : Prop :=
  d.1 + 1 < d.2 ∧ d.2 ≤ m ∧ d ≠ (0, m)

/-- An edge of the convex `(m + 1)`-gon with vertices `0, 1, …, m`: `(i, i + 1)` with `i + 1 ≤ m`,
or the root edge `e₀ = (0, m)`. -/
@[enumerative_combinatorics "def_6_2_p169_polygon_edge"]
def IsPolygonEdge (m : ℕ) (d : ℕ × ℕ) : Prop :=
  (d.1 + 1 = d.2 ∧ d.2 ≤ m) ∨ d = (0, m)

/-- Two chords `d = (a, b)`, `e = (c, d')` of a convex polygon, with `d` starting first, cross in
their interiors: `a < c < b < d'`. -/
@[enumerative_combinatorics "def_6_2_p169_crosses"]
def Crosses (d e : ℕ × ℕ) : Prop :=
  d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2

open scoped Classical in
/-- The number of sides of the region of a dissection `D` (a set of noncrossing diagonals) lying
directly below the chord `c = (a, b)`: the number of vertices `v ∈ [a, b]` not strictly inside a
chord `d ≠ c` of `D` with `a ≤ d.1` and `d.2 ≤ b`. -/
@[enumerative_combinatorics "def_6_2_p169_region_sides"]
noncomputable def regionSides (D : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : ℕ :=
  ((Finset.Icc c.1 c.2).filter fun v =>
    ¬ ∃ d ∈ D, d ≠ c ∧ c.1 ≤ d.1 ∧ d.2 ≤ c.2 ∧ d.1 < v ∧ v < d.2).card

/-- A dissection of the convex `(m + 1)`-gon into `n - m` regions, each a `k`-gon with
`k - 1 ∈ S` (class (vi) of Proposition 6.2.1): a set `D` of pairwise noncrossing diagonals and,
for each chord `c` (an edge or a member of `D`), a number `μ c` of extra curved copies of `c`,
each bounding a `2`-gon. The straight regions are the regions directly below the chords of
`D ∪ {e₀}`; each is a `k`-gon with `k - 1 ∈ S`; 2-gons occur only if `1 ∈ S`; and there are
`#D + 1 + ∑ μ = n - m` regions in all. -/
@[enumerative_combinatorics "def_6_2_p169_dissection"]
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
@[enumerative_combinatorics "def_6_2_p173_ballot"]
def ballotSeqs (n : ℕ) : Set (List ℤ) :=
  {l | l.length = 2 * n ∧ (∀ i ∈ l, i = 1 ∨ i = -1) ∧ (∀ j, 0 ≤ (l.take j).sum) ∧ l.sum = 0}

/-- Dyck paths (Corollary 6.2.3(iv)): lattice paths, as lists of steps, from `(0, 0)` to
`(2n, 0)` with steps `(1, 1)` and `(1, -1)`, never passing below the `x`-axis. -/
@[enumerative_combinatorics "def_6_2_p173_dyck_path"]
def dyckPaths (n : ℕ) : Set (List (ℤ × ℤ)) :=
  {p | (∀ s ∈ p, s = (1, 1) ∨ s = (1, -1)) ∧ p.sum = (2 * (n : ℤ), 0) ∧
    ∀ j, 0 ≤ (p.take j).sum.2}

/-- Triangulations of the convex `(n + 2)`-gon with vertices `0, 1, …, n + 1` (Corollary
6.2.3(vi)): sets of `n - 1` pairwise noncrossing diagonals all of whose regions are triangles. -/
@[enumerative_combinatorics "def_6_2_p173_triangulation"]
def polygonTriangulations (n : ℕ) : Set (Finset (ℕ × ℕ)) :=
  {D | (∀ d ∈ D, IsPolygonDiagonal (n + 1) d) ∧ (∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) ∧
    D.card = n - 1 ∧ ∀ c ∈ insert (0, n + 1) D, regionSides D c = 3}

/-! ### Generating functions (Proposition 6.2.4, p. 173) -/

open scoped Classical in
/-- The power series `∑_{j ∈ S} y^j` (p. 173); for a series `u` with zero constant term,
`∑_{j ∈ S} u^j` is its composition `(charSeries R S).subst u`. -/
@[enumerative_combinatorics "def_6_2_p173_char_series"]
noncomputable def charSeries (R : Type*) [CommRing R] (S : Set ℕ) : PowerSeries R :=
  PowerSeries.mk fun j => if j ∈ S then 1 else 0

/-- The generating function `u(t, x) = ∑_{n ≥ 0} ∑_{m ≥ 0} T_S(m, n) t^m x^n` of plane `S`-trees
(Proposition 6.2.4), with `t = X 0` and `x = X 1`. -/
@[enumerative_combinatorics "def_6_2_p173_tree_gf"]
noncomputable def treeBivariateGF (R : Type*) [CommRing R] (S : Set ℕ) :
    MvPowerSeries (Fin 2) R :=
  fun e => (numSTrees S (e 0) (e 1) : R)

end TreeSTrees

/-! ### Lattice paths in the plane (Section 6.3) -/

section LatticePathStepSets

/-- The number `N_S(m, n; l)` of `S`-paths of length `l` from `(0, 0)` to `(m, n)`: sequences
`σ = (v₁, …, v_l) ∈ S^l` with `v₁ + ⋯ + v_l = (m, n)` (p. 184). -/
@[enumerative_combinatorics "def_6_3_p184_num_paths"]
noncomputable def numPaths (S : Set (ℕ × ℕ)) (m n l : ℕ) : ℕ :=
  {σ : Fin l → ℕ × ℕ | (∀ i, σ i ∈ S) ∧ ∑ i, σ i = (m, n)}.ncard

/-- The total number `N_S(m, n) = ∑_l N_S(m, n; l)` of `S`-paths from `(0, 0)` to `(m, n)`
(p. 184). The book defines it when `(0, 0) ∉ S`, where only finitely many terms are nonzero. -/
@[enumerative_combinatorics "def_6_3_p184_num_paths_total"]
noncomputable def numPathsTotal (S : Set (ℕ × ℕ)) (m n : ℕ) : ℕ :=
  ∑ᶠ l, numPaths S m n l

/-- The generating function `F_S(s, t; z) = ∑_{m,n,l} N_S(m, n; l) sᵐ tⁿ zˡ`, a power series in
the variables `0 = s`, `1 = t`, `2 = z` (p. 184). -/
@[enumerative_combinatorics "def_6_3_p184_path_gf"]
noncomputable def pathGF (S : Set (ℕ × ℕ)) : MvPowerSeries (Fin 3) ℤ :=
  fun e => numPaths S (e 0) (e 1) (e 2)

/-- The generating function `G_S(s, t) = ∑_{m,n} N_S(m, n) sᵐ tⁿ`, a power series in the
variables `0 = s`, `1 = t` (p. 184; the book writes it `F_S(s, t; 1)` when `(0, 0) ∉ S`). -/
@[enumerative_combinatorics "def_6_3_p184_path_total_gf"]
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
@[enumerative_combinatorics "def_6_4_p187_derivative_span"]
noncomputable def derivSpan (u : K⟦X⟧) : Submodule (RatFunc K) (LaurentSeries K) :=
  Submodule.span (RatFunc K)
    (Set.range fun i : ℕ => (HahnSeries.ofPowerSeries ℤ K ((d⁄dX K)^[i] u) : LaurentSeries K))

/-- A power series `u ∈ K[[x]]` is D-finite (differentiably finite) if it satisfies a linear
differential equation `p_d(x)u⁽ᵈ⁾ + ⋯ + p₁(x)u' + p₀(x)u = 0` with polynomial coefficients
`pᵢ ∈ K[x]` and `p_d ≠ 0` ((6.31), condition (ii) of Proposition 6.4.1, p. 187). -/
@[enumerative_combinatorics "def_6_4_p187_dfinite"]
def IsDFinite (u : K⟦X⟧) : Prop :=
  ∃ (d : ℕ) (p : Fin (d + 1) → K[X]), p (Fin.last d) ≠ 0 ∧
    ∑ i, (p i : K⟦X⟧) * (d⁄dX K)^[i] u = 0

/-! ### P-recursive functions (p. 188) -/

/-- A function `f : ℕ → K` is P-recursive (polynomially recursive) if there are polynomials
`P₀, …, P_e ∈ K[n]` with `P_e ≠ 0` such that
`P_e(n)f(n + e) + P_{e-1}(n)f(n + e - 1) + ⋯ + P₀(n)f(n) = 0` for all `n ∈ ℕ` ((6.34),
p. 188). -/
@[enumerative_combinatorics "def_6_4_p188_precursive"]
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
@[enumerative_combinatorics "def_6_6_p203_substitution"]
def substNC (R : ι → NCPowerSeries X K) :
    MonoidAlgebra K (FreeMonoid (X ⊕ ι)) →ₐ[K] NCPowerSeries X K :=
  MonoidAlgebra.lift K (NCPowerSeries X K) (FreeMonoid (X ⊕ ι))
    (FreeMonoid.lift (Sum.elim ofLetter R))

/-- A proper algebraic system `zᵢ = pᵢ`, given by the tuple `(pᵢ)` of polynomials
`pᵢ ∈ K⟨X ∪ Z⟩` (Definition 6.6.1): each `pᵢ` has no constant term, `⟨pᵢ, 1⟩ = 0`, and no linear
term in the unknowns, `⟨pᵢ, zⱼ⟩ = 0` for every `j`. The unknowns `zⱼ` are indexed by `ι`. -/
@[enumerative_combinatorics "def_6_6_1"]
def IsProperAlgebraicSystem (p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))) : Prop :=
  ∀ i, (p i).coeff 1 = 0 ∧ ∀ j, (p i).coeff (FreeMonoid.of (Sum.inr j)) = 0

/-- A (strong) solution of the system `zᵢ = pᵢ`: a tuple `(Rᵢ)` of series with zero constant
terms such that `Rᵢ = pᵢ(X, Z)_{zⱼ = Rⱼ}` for every `i` ((6.49), p. 203). Each `Rᵢ` is a
component of the solution. -/
@[enumerative_combinatorics "def_6_6_p203_solution"]
def IsAlgSystemSolution (p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι)))
    (R : ι → NCPowerSeries X K) : Prop :=
  ∀ i, constantCoeff (R i) = 0 ∧ R i = substNC R (p i)

/-- A series `S ∈ K⟨⟨X⟩⟩` is algebraic if `S - ⟨S, 1⟩` is a component of the solution of a proper
algebraic system `z₁ = p₁, …, zₙ = pₙ` (Definition 6.6.4(a)); these series form `K_alg⟨⟨X⟩⟩`. -/
@[enumerative_combinatorics "def_6_6_4a"]
def IsAlgebraicNC (S : NCPowerSeries X K) : Prop :=
  ∃ (n : ℕ) (p : Fin n → MonoidAlgebra K (FreeMonoid (X ⊕ Fin n))) (R : Fin n → NCPowerSeries X K)
    (i : Fin n), IsProperAlgebraicSystem p ∧ IsAlgSystemSolution p R ∧
      R i = S - algebraMap K (NCPowerSeries X K) (constantCoeff S)

end ProperSystems

namespace NCPowerSeries

variable {X K : Type*}

/-- The support `supp(S) = {w ∈ X* : ⟨S, w⟩ ≠ 0}` of a series, a language over `X`
(Definition 6.6.4(b)). Words are Mathlib's lists, as `Language X = Set (List X)`. -/
@[enumerative_combinatorics "def_6_6_4b"]
def support [Zero K] (S : NCPowerSeries X K) : Language X :=
  {l | coeff (FreeMonoid.ofList l) S ≠ 0}

open Classical in
/-- A language `L ⊆ X*` read as the series `∑_{w ∈ L} w` (p. 206). -/
@[enumerative_combinatorics "def_6_6_p206_char_series"]
def ofLanguage (K : Type*) [Zero K] [One K] (L : Language X) : NCPowerSeries X K :=
  fun w => if w.toList ∈ L then 1 else 0

/-- The Hadamard product `S ⊙ T = ∑_w ⟨S, w⟩⟨T, w⟩ w` of two series (p. 207). -/
@[enumerative_combinatorics "def_6_6_p207_hadamard"]
def hadamard [Mul K] (S T : NCPowerSeries X K) : NCPowerSeries X K :=
  fun w => coeff w S * coeff w T

end NCPowerSeries

section Languages

variable {X : Type*}

/-- A language `L ⊆ X*` is rational if it is the support of a rational series over `K`
(Definition 6.6.4(b)). -/
@[enumerative_combinatorics "def_6_6_4b"]
def IsRationalLanguage (K : Type*) [CommRing K] (L : Language X) : Prop :=
  ∃ S : NCPowerSeries X K, S.IsRational ∧ S.support = L

/-- A language `L ⊆ X*` is algebraic if it is the support of an algebraic series over `K`
(Definition 6.6.4(b)). -/
@[enumerative_combinatorics "def_6_6_4b"]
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
@[enumerative_combinatorics "def_6_6_p205_delta"]
def wordToFreeGroup : FreeMonoid (α ⊕ α) →* FreeGroup α :=
  FreeMonoid.lift letterToFreeGroup

/-- The language `Δ` of the words in `x_a`, `y_a` that reduce to the empty word under the relations
`x_a y_a = y_a x_a = 1`, i.e. whose image in the free group, after replacing each `y_a` with
`x_a⁻¹`, is the identity (Example 6.6.8, pp. 205-206). -/
@[enumerative_combinatorics "def_6_6_p205_delta"]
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
@[enumerative_combinatorics "def_6_7_p209_well_defined"]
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
@[enumerative_combinatorics "def_1_2_p25_partial_sum_set"]
def partialSumSet {n : ℕ} (c : Composition n) : Finset ℕ :=
  (range (c.length - 1)).image fun i => (c.blocks.take (i + 1)).sum

end CountingCompositions

section PermutationPatternAvoidance

open Finset

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A word `w` has a decreasing subsequence of length `k`: positions `i₁ < ⋯ < i_k` with
`w i₁ > ⋯ > w i_k`. -/
@[enumerative_combinatorics "def_1_5_p48_subsequence"]
def HasDecreasingSubseq (w : Fin n → α) (k : ℕ) : Prop :=
  ∃ f : Fin k → Fin n, (∀ a b, a < b → f a < f b) ∧ ∀ a b, a < b → w (f b) < w (f a)

/-- Having a decreasing subsequence of length `k` is decidable. -/
instance (w : Fin n → α) (k : ℕ) : Decidable (HasDecreasingSubseq w k) := by
  unfold HasDecreasingSubseq; infer_instance

end PermutationPatternAvoidance

section Partition

open Finset Polynomial

/-- `p(n)`: the number of partitions of `n`. -/
@[enumerative_combinatorics "def_1_7_p65_num_partitions"]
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
@[enumerative_combinatorics "def_7_1_p286_perm_invariant"]
def permInvariant : Subalgebra R (MvPowerSeries ℕ R) :=
  ⨅ σ : Equiv.Perm ℕ,
    AlgHom.equalizer ((renameEquiv R σ : MvPowerSeries ℕ R ≃ₐ[R] MvPowerSeries ℕ R) :
      MvPowerSeries ℕ R →ₐ[R] MvPowerSeries ℕ R) (AlgHom.id R _)

/-- `f` has degree at most `N`: every monomial of degree `> N` has coefficient `0`. -/
@[enumerative_combinatorics "def_7_1_p286_degree_le"]
def DegreeLE (N : ℕ) (f : MvPowerSeries ℕ R) : Prop :=
  ∀ d : ℕ →₀ ℕ, N < d.degree → coeff d f = 0

/-- The series of bounded degree (p. 286). -/
@[enumerative_combinatorics "def_7_1_p286_bounded_degree"]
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
@[enumerative_combinatorics "def_7_1_p287_lambda"]
def symmetricFunctions : Subalgebra R (MvPowerSeries ℕ R) :=
  permInvariant R ⊓ boundedDegree R

/-- The homogeneous series of degree `n`: the fixed points of `homogeneousComponent n`. -/
@[enumerative_combinatorics "def_7_1_p286_homogeneous"]
def homogeneousSeries (n : ℕ) : Submodule R (MvPowerSeries ℕ R) :=
  LinearMap.eqLocus LinearMap.id (homogeneousComponent n)

/-- `Λⁿ_R`, the symmetric functions homogeneous of degree `n` (p. 286). -/
@[enumerative_combinatorics "def_7_1_p286_homogeneous_symmetric"]
def symmetricFunctionsDeg (n : ℕ) : Submodule R (MvPowerSeries ℕ R) :=
  Subalgebra.toSubmodule (symmetricFunctions R) ⊓ homogeneousSeries R n

end Lambda

/-! ### Partitions (Section 7.2) -/

section Partitions

/-- The exponent vector of `x^λ = x_1^{λ_1} x_2^{λ_2} ⋯`: variable `i` gets `λ_{i+1}`. -/
@[enumerative_combinatorics "def_7_3_p289_x_lambda"]
def partitionExp {n : ℕ} (μ : n.Partition) : ℕ →₀ ℕ :=
  Finsupp.onFinset (range (μ.parts.sort (· ≥ ·)).length) (partitionPart μ) fun i hi => by
    rw [mem_range]
    by_contra h
    exact hi (List.getD_eq_default _ _ (Nat.le_of_not_lt h))

/-- The Young diagram of a partition: its rows are the parts in decreasing order. -/
@[enumerative_combinatorics "def_7_2_p287_young_diagram_of"]
def youngDiagramOf {n : ℕ} (μ : n.Partition) : YoungDiagram :=
  YoungDiagram.ofRowLens (μ.parts.sort (· ≥ ·))
    (List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _))

/-- The dominance order on `Par(n)` (p. 288): `μ ≤ λ` iff `μ_1 + ⋯ + μ_i ≤ λ_1 + ⋯ + λ_i` for
every `i`. -/
@[enumerative_combinatorics "def_7_2_p288_dominance"]
def DominanceLE {n : ℕ} (μ l : n.Partition) : Prop :=
  ∀ i : ℕ, ∑ j ∈ range i, partitionPart μ j ≤ ∑ j ∈ range i, partitionPart l j

/-- The exponent vector of the squarefree monomial `x_1 x_2 ⋯ x_n`. -/
@[enumerative_combinatorics "def_7_4_p290_ones_exp"]
def onesExp (n : ℕ) : ℕ →₀ ℕ := ∑ i ∈ range n, single i 1

/-- The partition `⟨1ⁿ⟩` of `n`. -/
@[enumerative_combinatorics "def_7_4_p290_ones_partition"]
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
@[enumerative_combinatorics "def_7_3_p289_exp_multiset"]
def expMultiset (d : ℕ →₀ ℕ) : Multiset ℕ := d.support.val.map d

/-- The monomial symmetric function `m_λ` (p. 289): the sum of the monomials whose nonzero
exponents are the parts of `λ`. -/
@[enumerative_combinatorics "def_7_3_p289_monomial"]
def monomialSymm {n : ℕ} (μ : n.Partition) : MvPowerSeries ℕ R :=
  fun d => by classical exact if expMultiset d = μ.parts then 1 else 0

/-- The elementary symmetric function `e_n` ((7.2), p. 290): the sum of the squarefree
monomials of degree `n` (`e_0 = 1`). -/
@[enumerative_combinatorics "def_7_4_p290_elementary"]
def esymmFun (n : ℕ) : MvPowerSeries ℕ R :=
  fun d => by classical exact if d.degree = n ∧ ∀ i, d i ≤ 1 then 1 else 0

/-- `e_λ = e_{λ_1} e_{λ_2} ⋯` ((7.2), p. 290). -/
@[enumerative_combinatorics "def_7_4_p290_elementary"]
def esymmPartFun {n : ℕ} (μ : n.Partition) : MvPowerSeries ℕ R :=
  (μ.parts.map (esymmFun R)).prod

/-- The complete homogeneous symmetric function `h_n` ((7.6), p. 294): the sum of all monomials
of degree `n` (`h_0 = 1`). -/
@[enumerative_combinatorics "def_7_5_p294_complete"]
def hsymmFun (n : ℕ) : MvPowerSeries ℕ R :=
  fun d => by classical exact if d.degree = n then 1 else 0

/-- `h_λ = h_{λ_1} h_{λ_2} ⋯` ((7.6), p. 294). -/
@[enumerative_combinatorics "def_7_5_p294_complete"]
def hsymmPartFun {n : ℕ} (μ : n.Partition) : MvPowerSeries ℕ R :=
  (μ.parts.map (hsymmFun R)).prod

/-- The power sum `p_n = ∑ᵢ xᵢⁿ` for `n ≥ 1`, and `p_0 = m_∅ = 1` (p. 297). -/
@[enumerative_combinatorics "def_7_7_p297_power_sum"]
def psumFun (n : ℕ) : MvPowerSeries ℕ R :=
  fun d => by
    classical exact
      if n = 0 then (if d = 0 then 1 else 0) else if ∃ i, d = single i n then 1 else 0

/-- `p_λ = p_{λ_1} p_{λ_2} ⋯` (p. 297). -/
@[enumerative_combinatorics "def_7_7_p297_power_sum"]
def psumPartFun {n : ℕ} (μ : n.Partition) : MvPowerSeries ℕ R :=
  (μ.parts.map (psumFun R)).prod

/-- `h_k` for an integer index, with `h_k = 0` for `k < 0`, as in (7.68). -/
@[enumerative_combinatorics "def_7_16_p342_h_int"]
def hsymmInt (k : ℤ) : MvPowerSeries ℕ R := if k < 0 then 0 else hsymmFun R k.toNat

/-- `e_k` for an integer index, with `e_k = 0` for `k < 0`, as in (7.70). -/
@[enumerative_combinatorics "def_7_16_p344_e_int"]
def esymmInt (k : ℤ) : MvPowerSeries ℕ R := if k < 0 then 0 else esymmFun R k.toNat

end Bases

/-! ### `ℕ`-matrices and the Cauchy kernels (Sections 7.4-7.5) -/

section Matrices

/-- `row(A)` (p. 290): `i ↦ ∑_j A (i, j)`, a weak composition. -/
@[enumerative_combinatorics "def_7_4_p290_row_col"]
def rowSums (A : ℕ × ℕ →₀ ℕ) : ℕ →₀ ℕ := A.mapDomain Prod.fst

/-- `col(A)` (p. 290): `j ↦ ∑_i A (i, j)`, a weak composition. -/
@[enumerative_combinatorics "def_7_4_p290_row_col"]
def colSums (A : ℕ × ℕ →₀ ℕ) : ℕ →₀ ℕ := A.mapDomain Prod.snd

/-- A `(0,1)`-matrix (p. 290): every entry is `0` or `1`. -/
@[enumerative_combinatorics "def_7_4_p290_zero_one"]
def IsZeroOneMatrix (A : ℕ × ℕ →₀ ℕ) : Prop := ∀ p, A p ≤ 1

/-- `M_{αβ}` (Proposition 7.4.1, p. 290): the number of `(0,1)`-matrices `A` with
`row(A) = α` and `col(A) = β`. -/
@[enumerative_combinatorics "def_7_4_p290_M"]
def zeroOneMatrixCount (a b : ℕ →₀ ℕ) : ℕ :=
  Nat.card {A : ℕ × ℕ →₀ ℕ // IsZeroOneMatrix A ∧ rowSums A = a ∧ colSums A = b}

/-- `N_{αβ}` (Proposition 7.5.1, p. 294): the number of `ℕ`-matrices `A` with `row(A) = α` and
`col(A) = β`. -/
@[enumerative_combinatorics "def_7_5_p294_N"]
def natMatrixCount (a b : ℕ →₀ ℕ) : ℕ :=
  Nat.card {A : ℕ × ℕ →₀ ℕ // rowSums A = a ∧ colSums A = b}

variable (R : Type*) [CommRing R]

/-- `f ↦ f(x)`: a series in the `x`-alphabet of `MvPowerSeries (ℕ ⊕ ℕ) R`. -/
@[enumerative_combinatorics "def_7_4_p292_x_vars"]
def xVars : MvPowerSeries ℕ R →ₐ[R] MvPowerSeries (ℕ ⊕ ℕ) R := rename Sum.inl

/-- `f ↦ f(y)`: a series in the `y`-alphabet of `MvPowerSeries (ℕ ⊕ ℕ) R`. -/
@[enumerative_combinatorics "def_7_4_p292_y_vars"]
def yVars : MvPowerSeries ℕ R →ₐ[R] MvPowerSeries (ℕ ⊕ ℕ) R := rename Sum.inr

/-- The Cauchy kernel `∏_{i,j} (1 - x_i y_j)⁻¹` ((7.9), p. 296), coefficientwise: the
coefficient of `x^a y^b` is `N_{ab}`. -/
@[enumerative_combinatorics "def_7_5_p296_cauchy_kernel"]
def cauchyKernel : MvPowerSeries (ℕ ⊕ ℕ) R :=
  fun d => (natMatrixCount (sumFinsuppEquivProdFinsupp d).1 (sumFinsuppEquivProdFinsupp d).2 : R)

/-- The dual Cauchy kernel `∏_{i,j} (1 + x_i y_j)` ((7.4), p. 292), coefficientwise: the
coefficient of `x^a y^b` is `M_{ab}`. -/
@[enumerative_combinatorics "def_7_4_p292_dual_cauchy_kernel"]
def dualCauchyKernel : MvPowerSeries (ℕ ⊕ ℕ) R :=
  fun d =>
    (zeroOneMatrixCount (sumFinsuppEquivProdFinsupp d).1 (sumFinsuppEquivProdFinsupp d).2 : R)

end Matrices

/-! ### `z_λ` and `ε_λ` (Section 7.7) -/

section PartitionNumbers

/-- `z_λ = 1^{m_1} m_1! 2^{m_2} m_2! ⋯` ((7.17), p. 298), `m_i` the multiplicity of `i` in `λ`. -/
@[enumerative_combinatorics "def_7_7_p298_z"]
def zee {n : ℕ} (μ : n.Partition) : ℕ :=
  ∏ i ∈ μ.parts.toFinset, i ^ μ.parts.count i * (μ.parts.count i).factorial

/-- `ε_λ = (-1)^{m_2 + m_4 + ⋯}` ((7.19), p. 299): the parity of the number of even parts. -/
@[enumerative_combinatorics "def_7_7_p299_epsilon"]
def partitionSign {n : ℕ} (μ : n.Partition) : ℤ :=
  (-1) ^ (μ.parts.filter Even).card

end PartitionNumbers

/-! ### Coordinates, `ω` and the scalar product (Sections 7.6, 7.9) -/

section Coordinates

variable (R : Type*) [CommRing R]

/-- The transition matrix from a family `b` indexed by `Par(n)` to the `m_μ`: entry `(λ, μ)` is
the coefficient of `x^μ` in `b_λ`. -/
@[enumerative_combinatorics "def_7_6_p296_transition_matrix"]
def monomialTransition {n : ℕ} (b : n.Partition → MvPowerSeries ℕ R) :
    Matrix n.Partition n.Partition R :=
  fun lam μ => coeff (partitionExp μ) (b lam)

/-- The coordinates of (the degree-`n` part of) `f` in the family `b`: the `m`-coordinates of
`f` times the inverse of the transition matrix. Mathlib's `Matrix.inv` is total, so no
invertibility hypothesis is needed to define it; when `b` is a basis of `Λⁿ_R` these are the
coordinates of `f` in `b`. -/
@[enumerative_combinatorics "def_7_6_p296_basis_coord"]
def basisCoord {n : ℕ} (b : n.Partition → MvPowerSeries ℕ R) (f : MvPowerSeries ℕ R)
    (lam : n.Partition) : R :=
  ∑ μ : n.Partition, coeff (partitionExp μ) f * (monomialTransition R b)⁻¹ μ lam

/-- The involution `ω` (p. 296), `ω(e_λ) = h_λ` extended linearly: the coefficient of `x^d` in
`ω f` is `∑_{λ ⊢ |d|} c_λ [x^d] h_λ`, where `c` are the coordinates of the degree-`|d|` part of
`f` in the basis `e_λ`. -/
@[enumerative_combinatorics "def_7_6_p296_omega"]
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
@[enumerative_combinatorics "def_7_9_p306_hall_gram"]
def hallGram (n : ℕ) : Matrix n.Partition n.Partition R :=
  (monomialTransition R fun μ : n.Partition => hsymmPartFun R μ).transpose

/-- The degree-`n` part of the scalar product:
`⟨f, g⟩ₙ = ∑_{λ, μ ⊢ n} [x^λ]f · (N⁻¹)_{λμ} · [x^μ]g`. -/
@[enumerative_combinatorics "def_7_9_p306_scalar_product_deg"]
def hallInnerDeg (n : ℕ) : LinearMap.BilinForm R (MvPowerSeries ℕ R) :=
  ∑ lam : n.Partition, ∑ μ : n.Partition, ((hallGram R n)⁻¹ lam μ) •
    (LinearMap.mul R R).compl₁₂ (coeff (partitionExp lam)) (coeff (partitionExp μ))

/-- The scalar product `⟨f, g⟩` of Section 7.9 ((7.30), p. 306), for which `m_λ` and `h_μ` are
dual bases: the sum of the degree parts (finite on `Λ`; `∑ᶠ` is `0` when infinitely many
parts are nonzero). -/
@[enumerative_combinatorics "def_7_9_p306_scalar_product"]
def hallInner (f g : MvPowerSeries ℕ R) : R := ∑ᶠ n, hallInnerDeg R n f g

/-- Two families indexed by partitions are dual bases (p. 306): `⟨u_λ, v_μ⟩ = δ_{λμ}`. -/
@[enumerative_combinatorics "def_7_9_p306_dual_bases"]
def AreDualFamilies (u v : ∀ n : ℕ, n.Partition → MvPowerSeries ℕ R) : Prop :=
  ∀ n (lam μ : n.Partition), hallInner R (u n lam) (v n μ) = if lam = μ then 1 else 0

end Coordinates

/-! ### Specializations (Sections 7.5, 7.8) -/

section Specializations

variable (R : Type*) [CommRing R]

/-- `r_n(f) = f(x_1, …, x_n, 0, 0, …)` (p. 302), in power series in `n` variables. -/
@[enumerative_combinatorics "def_7_8_p302_r_n"]
def restrictVars (n : ℕ) : MvPowerSeries ℕ R →ₐ[R] MvPowerSeries (Fin n) R :=
  killCompl Fin.valEmbedding

/-- The stable principal specialization `ps(f) = f(1, q, q², …)` ((7.24), p. 302),
coefficientwise; on bounded-degree series each coefficient is a finite sum. -/
@[enumerative_combinatorics "def_7_8_p302_ps"]
def principalSpecialization (f : MvPowerSeries ℕ R) : PowerSeries R :=
  PowerSeries.mk fun k => ∑ᶠ d : ℕ →₀ ℕ, if (d.sum fun i e => i * e) = k then coeff d f else 0

/-- The principal specialization `ps_n(f) = f(1, q, …, q^{n-1})` (p. 302), a polynomial on
bounded-degree series (`0` by the convention of `∑ᶠ` when infinitely many terms survive). -/
@[enumerative_combinatorics "def_7_8_p302_ps_n"]
def principalSpecializationFin (n : ℕ) (f : MvPowerSeries ℕ R) : Polynomial R :=
  ∑ᶠ d : ℕ →₀ ℕ,
    if ∀ i ∈ d.support, i < n then Polynomial.monomial (d.sum fun i e => i * e) (coeff d f)
    else 0

/-- `f(1ⁿ)` ((7.8), p. 295): `x_1 = ⋯ = x_n = 1`, `x_{n+1} = ⋯ = 0`; it is `ps_n(f)` at
`q = 1` (`ps¹_n`, p. 303). -/
@[enumerative_combinatorics "def_7_5_p295_eval_ones"]
def evalOnes (n : ℕ) (f : MvPowerSeries ℕ R) : R :=
  (principalSpecializationFin R n f).eval 1

/-- The exponential specialization `ex` (p. 304), `ex(p_1) = t`, `ex(p_n) = 0` for `n ≥ 2`,
extended multiplicatively and linearly: `ex(f) = ∑_n c_{⟨1ⁿ⟩} tⁿ`, `c` the `p`-coordinates of
the degree-`n` part of `f`. -/
@[enumerative_combinatorics "def_7_8_p304_ex"]
def expSpecialization (f : MvPowerSeries ℕ ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => basisCoord ℚ (psumPartFun ℚ) f (onesPartition n)

/-- The `q`-exponential specialization `ex_q` (p. 305), `ex_q(h_n) = tⁿ/(n)!` extended
multiplicatively and linearly, with values in `ℚ[[q]][[t]]` (outer variable `t`). -/
@[enumerative_combinatorics "def_7_8_p305_ex_q"]
def qExpSpecialization (f : MvPowerSeries ℕ ℚ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun n => ∑ lam : n.Partition,
    PowerSeries.C (basisCoord ℚ (hsymmPartFun ℚ) f lam) *
      ((lam.parts.map fun i => ((qFactorial ℚ i : Polynomial ℚ) : PowerSeries ℚ)).prod)⁻¹

end Specializations

/-! ### Tableaux, Schur functions and Kostka numbers (Section 7.10) -/

section Tableaux

/-- The type of a tableau (p. 309): `k ↦ #{cells with entry k}`. -/
@[enumerative_combinatorics "def_7_10_p309_type"]
def tabContent {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (k : ℕ) : ℕ :=
  (μ.cells.filter fun c => T c.1 c.2 = k).card

/-- The Kostka number `K_{λα}` (p. 311): the number of SSYT of shape `λ` and type `α`. -/
@[enumerative_combinatorics "def_7_10_p311_kostka"]
def kostka (lam : YoungDiagram) (α : ℕ →₀ ℕ) : ℕ :=
  Nat.card {T : SemistandardYoungTableau lam // ∀ k, tabContent T k = α k}

/-- The Schur function `s_λ = ∑_T x^T` (Definition 7.10.1), over the SSYT of shape `λ`:
the coefficient of `x^α` is `K_{λα}`. -/
@[enumerative_combinatorics "def_7_10_1"]
def schurFun (R : Type*) [CommRing R] (lam : YoungDiagram) : MvPowerSeries ℕ R :=
  fun d => (kostka lam d : R)

/-- A semistandard tableau of skew shape `λ/μ` (p. 309), entries in `ℕ`: weakly increasing
along rows and strictly increasing down columns on the cells of `λ` not in `μ`, and `0`
elsewhere. The field `inner_le` makes the type empty unless `μ ⊆ λ`, so `s_{λ/μ} = 0` and
`K_{λ/μ, α} = 0` when `μ ⊄ λ` (the convention of p. 337). -/
@[enumerative_combinatorics "def_7_10_p309_skew_ssyt"]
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
@[enumerative_combinatorics "def_7_10_p309_type"]
def content (T : SkewSemistandardYoungTableau lam μ) (k : ℕ) : ℕ :=
  ((lam.cells \ μ.cells).filter fun c => T c.1 c.2 = k).card

end SkewSemistandardYoungTableau

/-- The skew Kostka number `K_{λ/μ, α}` (p. 311): the number of SSYT of shape `λ/μ` and type
`α`; it is `0` unless `μ ⊆ λ`. -/
@[enumerative_combinatorics "def_7_10_p311_skew_kostka"]
def skewKostka (lam μ : YoungDiagram) (α : ℕ →₀ ℕ) : ℕ :=
  Nat.card {T : SkewSemistandardYoungTableau lam μ // ∀ k, T.content k = α k}

/-- The skew Schur function `s_{λ/μ} = ∑_T x^T` (Definition 7.10.1), over the SSYT of shape
`λ/μ`: the coefficient of `x^α` is `K_{λ/μ, α}`; it is `0` unless `μ ⊆ λ`. -/
@[enumerative_combinatorics "def_7_10_1"]
def skewSchurFun (R : Type*) [CommRing R] (lam μ : YoungDiagram) : MvPowerSeries ℕ R :=
  fun d => (skewKostka lam μ d : R)

/-- A reverse SSYT (column-strict plane partition) of skew shape `λ/μ` (p. 314), entries in `ℕ`:
weakly decreasing along rows and strictly decreasing down columns on the cells of `λ/μ`, and `0`
elsewhere; the type is empty unless `μ ⊆ λ`. -/
@[enumerative_combinatorics "def_7_10_p314_reverse_ssyt"]
structure SkewReverseTableau (lam μ : YoungDiagram) where
  /-- `λ/μ` is a skew shape. -/
  inner_le : μ ≤ lam
  /-- `entry i j` is the entry in row `i`, column `j`. -/
  entry : ℕ → ℕ → ℕ
  row_weak' : ∀ {i j₁ j₂ : ℕ}, j₁ < j₂ → (i, j₂) ∈ lam → (i, j₁) ∉ μ → entry i j₂ ≤ entry i j₁
  col_strict' : ∀ {i₁ i₂ j : ℕ}, i₁ < i₂ → (i₂, j) ∈ lam → (i₁, j) ∉ μ → entry i₂ j < entry i₁ j
  zeros' : ∀ {i j : ℕ}, (i, j) ∉ lam ∨ (i, j) ∈ μ → entry i j = 0

/-- The type of a reverse SSYT: `k ↦ #{cells of λ/μ with entry k}`. -/
@[enumerative_combinatorics "def_7_10_p314_reverse_type"]
def SkewReverseTableau.content {lam μ : YoungDiagram} (T : SkewReverseTableau lam μ) (k : ℕ) :
    ℕ :=
  ((lam.cells \ μ.cells).filter fun c => T.entry c.1 c.2 = k).card

/-- `K̂_{λ/μ, α}` (p. 314): the number of reverse SSYT of shape `λ/μ` and type `α`. -/
@[enumerative_combinatorics "def_7_10_p314_reverse_kostka"]
def reverseKostka (lam μ : YoungDiagram) (α : ℕ →₀ ℕ) : ℕ :=
  Nat.card {T : SkewReverseTableau lam μ // ∀ k, T.content k = α k}

/-- A standard Young tableau (p. 312): an SSYT of shape `λ` and type `1ⁿ`, `n = |λ|`, i.e. with
entries `0, …, n - 1` (the book's `1, …, n`), each once. -/
@[enumerative_combinatorics "def_7_10_p312_is_standard"]
def IsStandardTableau {lam : YoungDiagram} (T : SemistandardYoungTableau lam) : Prop :=
  ∀ k, tabContent T k = onesExp lam.cells.card k

/-- The standard Young tableaux of shape `λ` (p. 312). -/
@[enumerative_combinatorics "def_7_10_p312_syt"]
abbrev StandardYoungTableau (lam : YoungDiagram) : Type :=
  {T : SemistandardYoungTableau lam // IsStandardTableau T}

/-- `f^λ`, the number of standard Young tableaux of shape `λ` (p. 312). -/
@[enumerative_combinatorics "def_7_10_p312_f_lambda"]
def numSYT (lam : YoungDiagram) : ℕ := Nat.card (StandardYoungTableau lam)

/-- `f^{λ/μ} = K_{λ/μ, 1^N}`, `N = |λ/μ|`, the number of standard tableaux of shape `λ/μ`
(p. 313). -/
@[enumerative_combinatorics "def_7_10_p313_skew_f"]
def numSkewSYT (lam μ : YoungDiagram) : ℕ :=
  skewKostka lam μ (onesExp (lam.cells \ μ.cells).card)

/-- The descent set `D(T)` of a standard tableau (p. 361), `1`-based as `descentSet`: the `i`
such that `i + 1` lies in a lower row than `i` (in our entries, `i` lower than `i - 1`). -/
@[enumerative_combinatorics "def_7_19_p361_syt_descent"]
def sytDescentSet {lam : YoungDiagram} (T : StandardYoungTableau lam) : Finset ℕ :=
  (range lam.cells.card).filter fun i => 1 ≤ i ∧
    ∃ c ∈ lam.cells, ∃ d ∈ lam.cells, T.1 c.1 c.2 + 1 = i ∧ T.1 d.1 d.2 = i ∧ c.1 < d.1

/-- The Littlewood-Richardson coefficient `c^λ_{μν} = ⟨s_λ, s_μ s_ν⟩` ((7.64), p. 338). -/
@[enumerative_combinatorics "def_7_15_p338_lr_coefficient"]
def lrCoeff (lam μ ν : YoungDiagram) : ℚ :=
  hallInner ℚ (schurFun ℚ lam) (schurFun ℚ μ * schurFun ℚ ν)

end Tableaux

/-! ### Hook lengths, contents and `b(λ)` (Section 7.21) -/

section Hooks

/-- The hook length `h(u) = λ_i + λ'_j - i - j + 1` of a cell `u = (i, j)` (p. 373), in
`0`-indexed form: arm `+` leg `+ 1` (meaningful for `u ∈ λ`). -/
@[enumerative_combinatorics "def_7_21_p373_hook_length"]
def hookLength (μ : YoungDiagram) (u : ℕ × ℕ) : ℕ :=
  μ.rowLen u.1 - u.2 + (μ.colLen u.2 - u.1) - 1

/-- The content `c(u) = j - i` of a cell `u = (i, j)` (p. 373). -/
@[enumerative_combinatorics "def_7_21_p373_content"]
def cellContent (u : ℕ × ℕ) : ℤ := (u.2 : ℤ) - u.1

/-- `b(λ) = ∑ (i - 1) λ_i` ((7.103), p. 374): the sum of the `0`-indexed row indices of the
cells. -/
@[enumerative_combinatorics "def_7_21_p374_b"]
def rowIndexSum (μ : YoungDiagram) : ℕ := ∑ u ∈ μ.cells, u.1

end Hooks

/-! ### Alternants (Section 7.15) -/

section Alternant

variable (R : Type*) [CommRing R]

/-- The alternant `a_α = ∑_{w ∈ 𝔖_n} ε_w w(x^α)` ((7.53), p. 334) in `n` variables, for any
exponent vector `α`. -/
@[enumerative_combinatorics "def_7_15_p334_alternant"]
def alternant {n : ℕ} (α : Fin n → ℕ) : MvPolynomial (Fin n) R :=
  ∑ w : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign w : ℤ) : R) • MvPolynomial.monomial (equivFunOnFinite.symm (α ∘ w)) 1

/-- The staircase exponent `δ = δ_n = (n - 1, n - 2, …, 1, 0)` of Section 7.15 (p. 334), so that
`a_δ` is the Vandermonde determinant. -/
@[enumerative_combinatorics "def_7_15_p334_staircase"]
def staircase (n : ℕ) : Fin n → ℕ := fun i => n - 1 - i

/-- The Schur polynomial `s_λ(x_1, …, x_n)` (Section 7.15): `s_λ` with `x_i = 0` for `i > n`,
as a polynomial (the restriction of the homogeneous series `s_λ` truncated above its degree
`|λ|`). -/
@[enumerative_combinatorics "def_7_15_p334_schur_poly"]
def schurPoly (n : ℕ) (lam : YoungDiagram) : MvPolynomial (Fin n) R :=
  MvPowerSeries.truncTotal (lam.cells.card + 1) (restrictVars R n (schurFun R lam))

end Alternant

/-! ### `q`-factorials `[k]! = (1 - q)(1 - q²) ⋯ (1 - q^k)` (Sections 7.19-7.23) -/

/-- `[k]!_x = [1]_x [2]_x ⋯ [k]_x` with `[i]_x = 1 - x^i` (p. 385; also the denominators
`(1 - q)(1 - q²) ⋯ (1 - qⁿ)` of 7.19 and 7.21), for an element `x` of any commutative ring. -/
@[enumerative_combinatorics "def_7_23_p385_q_bracket"]
def bracketFactorial {A : Type*} [CommRing A] (x : A) (k : ℕ) : A :=
  ∏ i ∈ range k, (1 - x ^ (i + 1))

/-! ### Quasisymmetric functions (Section 7.19) -/

section QSym

variable (R : Type*) [CommRing R]

/-- The nonzero exponents of `x^d`, read in increasing order of the variables. -/
def expSeq (d : ℕ →₀ ℕ) : List ℕ := (d.support.sort (· ≤ ·)).map d

/-- `f` is quasisymmetric (p. 356): `[x_{i₁}^{a₁} ⋯ x_{i_k}^{a_k}] f` depends only on
`(a₁, …, a_k)` for `i₁ < ⋯ < i_k`. -/
@[enumerative_combinatorics "def_7_19_p356_quasisymmetric"]
def IsQuasisymmetric (f : MvPowerSeries ℕ R) : Prop :=
  ∀ d e : ℕ →₀ ℕ, expSeq d = expSeq e → coeff d f = coeff e f

/-- `co(S) = (s₁, s₂ - s₁, …, n - s_{k-1})` for `S = {s₁ < ⋯ < s_{k-1}} ⊆ [n-1]` (p. 356);
elements of `S` outside `[n-1]` are ignored. -/
@[enumerative_combinatorics "def_7_19_p356_co"]
def compOfSet (n : ℕ) (S : Finset ℕ) : Composition n :=
  CompositionAsSet.toComposition
    { boundaries := univ.filter fun i : Fin n.succ => (i : ℕ) = 0 ∨ (i : ℕ) = n ∨ (i : ℕ) ∈ S
      zero_mem := by simp
      getLast_mem := by simp }

/-- The monomial quasisymmetric function `M_α = ∑_{i₁ < ⋯ < i_k} x_{i₁}^{α₁} ⋯ x_{i_k}^{α_k}`
((7.87), p. 357). -/
@[enumerative_combinatorics "def_7_19_p357_monomial_qsym"]
def monomialQSym {n : ℕ} (α : Composition n) : MvPowerSeries ℕ R :=
  fun d => if expSeq d = α.blocks then 1 else 0

/-- The exponent of `x^f = ∏_t x_{f(t)}`: `k ↦ #f⁻¹(k)`. -/
@[enumerative_combinatorics "def_7_24_p391_fun_content"]
def funContent {X : Type*} [Fintype X] (f : X → ℕ) : ℕ →₀ ℕ := ∑ t, single (f t) 1

/-- The fundamental quasisymmetric function `L_α = ∑ x_{i₁} ⋯ x_{iₙ}` over `i₁ ≤ ⋯ ≤ iₙ` with
`i_j < i_{j+1}` for `j ∈ S_α` ((7.89), p. 357), coefficientwise. -/
@[enumerative_combinatorics "def_7_19_p357_fundamental_qsym"]
def fundamentalQSym {n : ℕ} (α : Composition n) : MvPowerSeries ℕ R :=
  fun d => (Nat.card {i : Fin n → ℕ // (Monotone i ∧
    ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b) ∧
      funContent i = d} : R)

/-- `co(w) = co(D(w))` for `w ∈ 𝔖_n` (p. 356): the composition of `n` whose partial sums are the
descent set `D(w)` (`1`-based, Chapter 1's `descentSet`). -/
@[enumerative_combinatorics "def_7_19_p356_co_perm"]
def descentComp {n : ℕ} (w : Equiv.Perm (Fin n)) : Composition n :=
  compOfSet n (descentSet ⇑w)

end QSym

/-! ### Border strips (Section 7.17) -/

section BorderStrips

/-- Two cells share an edge. -/
@[enumerative_combinatorics "def_7_17_p345_cell_adj"]
def CellAdj (c d : ℕ × ℕ) : Prop :=
  (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) ∨ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1))

/-- A set of cells is connected (p. 345): any two of its cells are joined by a path of
edge-adjacent cells of the set (squares touching at a corner do not connect it). -/
@[enumerative_combinatorics "def_7_17_p345_connected"]
def IsConnectedCells (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ c ∈ S, ∀ d ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ CellAdj a b) c d

/-- No `2 × 2` square of cells. -/
@[enumerative_combinatorics "def_7_17_p345_no_two_by_two"]
def HasNoTwoByTwo (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j : ℕ, ¬ ((i, j) ∈ S ∧ (i, j + 1) ∈ S ∧ (i + 1, j) ∈ S ∧ (i + 1, j + 1) ∈ S)

/-- A border strip as a set of cells (p. 345): connected, with no `2 × 2` square; the empty set
is allowed (the empty border strip, p. 347). -/
@[enumerative_combinatorics "def_7_17_p345_border_strip"]
def IsBorderStripCells (S : Finset (ℕ × ℕ)) : Prop := IsConnectedCells S ∧ HasNoTwoByTwo S

/-- `λ/μ` is a (possibly empty) border strip (p. 345). -/
@[enumerative_combinatorics "def_7_17_p345_border_strip"]
def IsBorderStrip (lam μ : YoungDiagram) : Prop :=
  μ ≤ lam ∧ IsBorderStripCells (lam.cells \ μ.cells)

/-- The height `ht(B)` of a border strip (p. 345): its number of rows minus one (`0` for the
empty strip). -/
@[enumerative_combinatorics "def_7_17_p345_height"]
def cellsHeight (S : Finset (ℕ × ℕ)) : ℕ := (S.image Prod.fst).card - 1

end BorderStrips

/-! ### Plane partitions (Section 7.20) -/

/-- A plane partition (p. 365): an array `(π_{ij})_{i,j ≥ 1}` of nonnegative integers of finite
support, weakly decreasing along rows and down columns; `toFinsupp (i, j)` is the book's
`π_{i+1, j+1}`. -/
@[enumerative_combinatorics "def_7_20_p365_plane_partition"]
structure PlanePartition where
  /-- The entries, `(i, j) ↦ π_{i+1, j+1}`. -/
  toFinsupp : ℕ × ℕ →₀ ℕ
  antitone' : Antitone toFinsupp

namespace PlanePartition

variable (π : PlanePartition)

/-- The size `|π| = ∑ π_{ij}` (p. 365). -/
@[enumerative_combinatorics "def_7_20_p365_size"]
def size : ℕ := π.toFinsupp.sum fun _ v => v

/-- The trace `tr(π) = ∑ π_{ii}` (p. 365). -/
@[enumerative_combinatorics "def_7_20_p365_trace"]
def trace : ℕ := π.toFinsupp.sum fun p v => if p.1 = p.2 then v else 0

/-- The shape of `π` (p. 365): the Young diagram of its parts (nonzero entries). -/
@[enumerative_combinatorics "def_7_20_p365_shape"]
def shape : YoungDiagram where
  cells := π.toFinsupp.support
  isLowerSet := fun _ _ hba ha =>
    Finsupp.mem_support_iff.2 fun hb =>
      Finsupp.mem_support_iff.1 ha (Nat.le_zero.1 ((π.antitone' hba).trans_eq hb))

end PlanePartition

end

section RSK

/-- RSK's comparison (p. 316): `k` bumps an entry `a` with `k < a`. -/
@[enumerative_combinatorics "def_7_11_p316_rsk_lt"]
def rskLt : ℕ → ℕ → Bool := fun k a => decide (k < a)

/-- RSK*'s comparison (p. 331): `k` bumps an entry `a` with `k ≤ a`. -/
def rskStarLt : ℕ → ℕ → Bool := fun k a => decide (k ≤ a)

/-- Bump `k` into one row: `k` replaces the leftmost entry `a` with `lt k a` (returned), or is
appended at the end (nothing returned). -/
@[enumerative_combinatorics "def_7_11_p316_row_bump_by"]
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
@[enumerative_combinatorics "def_7_11_p318_rsk_list_by"]
def rskListBy (lt : ℕ → ℕ → Bool) (w : List (ℕ × ℕ)) : List (List ℕ) × List (List ℕ) :=
  w.foldl (rskStepBy lt) ([], [])

/-- Row insertion `P ← k` (p. 316). -/
@[enumerative_combinatorics "def_7_11_p316_row_insertion"]
def rowInsert : List (List ℕ) → ℕ → List (List ℕ) := rowInsertBy rskLt

/-- The insertion path `I(P ← k)` (p. 317), `0`-based positions. -/
@[enumerative_combinatorics "def_7_11_p317_insertion_path"]
def insertionPath : List (List ℕ) → ℕ → List (ℕ × ℕ) := insertionPathBy rskLt

/-- The cell added by `P ← k`. -/
def newCell : List (List ℕ) → ℕ → ℕ × ℕ := newCellBy rskLt

/-- RSK applied to a two-line array, given as the list of its columns. -/
def rskList : List (ℕ × ℕ) → List (List ℕ) × List (List ℕ) := rskListBy rskLt

/-- RSK* applied to a two-line array, given as the list of its columns. -/
def rskStarList : List (ℕ × ℕ) → List (List ℕ) × List (List ℕ) := rskListBy rskStarLt

/-- The two-line array `w_A` of an `ℕ`-matrix of finite support ((7.38), p. 318): its columns,
each `(i, j)` repeated `A (i, j)` times, in lexicographic order. -/
@[enumerative_combinatorics "def_7_11_p318_two_line_array"]
noncomputable def twoLineArray (A : ℕ × ℕ →₀ ℕ) : List (ℕ × ℕ) :=
  ((A.toMultiset.map toLex).sort (· ≤ ·)).map ofLex

/-- The RSK algorithm `A ↦ (P, Q)` (p. 318), as row lists. -/
@[enumerative_combinatorics "def_7_11_p318_rsk"]
noncomputable def rsk (A : ℕ × ℕ →₀ ℕ) : List (List ℕ) × List (List ℕ) :=
  rskList (twoLineArray A)

/-- The dual RSK algorithm `A ↦ (P, Q)` (RSK*, p. 331), as row lists. -/
@[enumerative_combinatorics "def_7_14_p331_dual_rsk"]
noncomputable def rskStar (A : ℕ × ℕ →₀ ℕ) : List (List ℕ) × List (List ℕ) :=
  rskStarList (twoLineArray A)

/-- The row lists of a Mathlib semistandard tableau, rows top to bottom. -/
@[enumerative_combinatorics "def_7_11_p318_ssyt_rows"]
def ssytRows {μ : YoungDiagram} (T : SemistandardYoungTableau μ) : List (List ℕ) :=
  μ.rowLens.mapIdx fun i l => (List.range l).map fun j => T i j

/-- The transpose `Aᵗ` of an `ℕ`-matrix (p. 324). -/
@[enumerative_combinatorics "def_7_13_p324_transpose"]
noncomputable def transposeMat (A : ℕ × ℕ →₀ ℕ) : ℕ × ℕ →₀ ℕ :=
  A.equivMapDomain (Equiv.prodComm ℕ ℕ)

/-- The permutation matrix of `w ∈ 𝔖_n` (p. 320), as an `ℕ`-matrix: a `1` in each position
`(i, w i)`. -/
@[enumerative_combinatorics "def_7_11_p320_permutation_matrix"]
noncomputable def permNatMatrix {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ × ℕ →₀ ℕ :=
  ∑ i : Fin n, single ((i : ℕ), (w i : ℕ)) 1

/-- The standardization of a word (p. 321): the `c₁` smallest letters become `0, …, c₁ - 1`
from left to right, and so on. -/
def stdWord (l : List ℕ) : List ℕ :=
  l.mapIdx fun p a => l.countP (· < a) + (l.take p).count a

/-- The standardization `w̃_A` of a two-line array (p. 321): top line `0, 1, …, n - 1`, bottom
line standardized. -/
@[enumerative_combinatorics "def_7_11_p321_standardization"]
def standardize (w : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range w.length).zip (stdWord (w.map Prod.snd))

end RSK

end SymmetricFunction

section PartitionRevLex

open Finset

/-- Reverse lexicographic order on `Par(n)` (p. 289): `μ ≤^R λ` iff `μ = λ`, or for some `i`,
`μ_1 = λ_1, …, μ_i = λ_i` and `μ_{i+1} < λ_{i+1}` (here `0`-indexed). -/
@[enumerative_combinatorics "def_7_2_p289_revlex"]
def RevLexLE {n : ℕ} (μ l : n.Partition) : Prop :=
  μ = l ∨ ∃ i : ℕ, (∀ j < i, partitionPart μ j = partitionPart l j) ∧
    partitionPart μ i < partitionPart l i

end PartitionRevLex

section SymmetricFunctionSpecialization

open MvPolynomial

noncomputable section

/-- A specialization of `Λ` (Definition 7.8.1): a unital ring homomorphism from `Λ = Λ_ℚ` to a
commutative `ℚ`-algebra `A` (a ring homomorphism between `ℚ`-algebras is `ℚ`-linear). -/
@[enumerative_combinatorics "def_7_8_1"]
abbrev Specialization (A : Type*) [CommRing A] [Algebra ℚ A] :=
  symmetricFunctions ℚ →ₐ[ℚ] A

variable (R : Type*) [CommRing R]

/-- The involution `ω_n` of `Λ_n` (Proposition 7.8.2(b), p. 302): the algebra endomorphism of the
symmetric polynomials in `n` variables with `e_k ↦ h_k` for `1 ≤ k ≤ n`, through Mathlib's
fundamental theorem `MvPolynomial.esymmAlgEquiv` (`Λ_n = R[e_1, …, e_n]`). -/
@[enumerative_combinatorics "def_7_8_p302_omega_n"]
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
@[enumerative_combinatorics "def_7_15_p336_scalar_product_n"]
def IsSchurScalarProduct (n : ℕ) (B : LinearMap.BilinForm ℚ (MvPolynomial (Fin n) ℚ)) : Prop :=
  ∀ lam mu : YoungDiagram, lam.colLen 0 ≤ n → mu.colLen 0 ≤ n →
    B (schurPoly ℚ n lam) (schurPoly ℚ n mu) = by classical exact if lam = mu then 1 else 0

/-- `λ/ν` is a horizontal strip (p. 339): `ν ⊆ λ` and no two cells of `λ/ν` lie in the same
column. Its size is the number of cells of `λ/ν`. -/
@[enumerative_combinatorics "def_7_15_p339_horizontal_strip"]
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
@[enumerative_combinatorics "def_7_17_p346_border_strip_tableau"]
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
@[enumerative_combinatorics "def_7_17_p347_height_tableau"]
def bstHeight {lam μ : YoungDiagram} {k : ℕ} (T : ↥(lam.cells \ μ.cells) → Fin k) : ℕ :=
  ∑ i : Fin k, cellsHeight (labelCells T i)

/-- `χ^{λ/μ}(α) = ∑_T (-1)^{ht(T)}` ((7.75), p. 347), over the border-strip tableaux `T` of shape
`λ/μ` and type `α`; it is `0` unless `μ ⊆ λ`. -/
@[enumerative_combinatorics "def_7_17_p347_chi"]
def borderStripChar (lam μ : YoungDiagram) (α : List ℕ) : ℤ := by
  classical
  exact ∑ T : ↥(lam.cells \ μ.cells) → Fin α.length with IsBorderStripTableau lam μ α T,
    (-1 : ℤ) ^ bstHeight T

/-- `χ^λ(ν)` for partitions `λ` and `ν` ((7.75) with `μ = ∅`), the parts of `ν` read in
decreasing order. -/
@[enumerative_combinatorics "def_7_17_p347_chi"]
def charValue {n m : ℕ} (lam : n.Partition) (ν : m.Partition) : ℤ :=
  borderStripChar (youngDiagramOf lam) ⊥ (ν.parts.sort (· ≥ ·))

/-- The staircase shape `δ = (m - 1, m - 2, …, 1)` of Proposition 7.17.7 (p. 348): the cells
`(i, j)` with `i + j + 2 ≤ m`. (Not the exponent vector `staircase n` of Section 7.15.) -/
@[enumerative_combinatorics "def_7_17_p348_staircase_shape"]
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
@[enumerative_combinatorics "def_7_18_p349_class_functions"]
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
@[enumerative_combinatorics "def_7_18_p349_scalar_product"]
def cfInner {G : Type*} [Fintype G] (f g : G → ℚ) : ℚ :=
  (Fintype.card G : ℚ)⁻¹ * ∑ w, f w * g w

/-- Induction of a function along a homomorphism `φ : H →* G` (p. 350):
`(ind f)(g) = (1/#H) ∑_{x ∈ G} ∑_{h ∈ H, φ h = x⁻¹ g x} f(h)`; for `φ` the inclusion of a subgroup
`H ≤ G` and `f` a class function this is the induced class function `ind_H^G f`. -/
@[enumerative_combinatorics "def_7_18_p350_induction"]
def indClassFun {H G : Type*} [Group H] [Group G] [Fintype H] [Fintype G] [DecidableEq G]
    (φ : H →* G) (f : H → ℚ) : G → ℚ :=
  fun g => (Fintype.card H : ℚ)⁻¹ * ∑ x : G, ∑ h : H, if φ h = x⁻¹ * g * x then f h else 0

/-- The Young subgroup `𝔖_α = 𝔖_{α_1} × ⋯ × 𝔖_{α_ℓ}` of `𝔖ₙ` (p. 350), `α` a composition of
`n`: the permutations that map each block of consecutive integers of `α` to itself. -/
@[enumerative_combinatorics "def_7_18_p350_young_subgroup"]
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
@[enumerative_combinatorics "def_7_18_p351_characteristic_map"]
def charMap (n : ℕ) (f : Equiv.Perm (Fin n) → ℚ) : MvPowerSeries ℕ ℚ :=
  (n.factorial : ℚ)⁻¹ • ∑ w : Equiv.Perm (Fin n), f w • psumPartFun ℚ w.partition

/-- The embedding `𝔖_m × 𝔖_n → 𝔖_{m+n}`, `𝔖_m` permuting `1, …, m` and `𝔖_n` permuting
`m + 1, …, m + n` (p. 352). -/
def youngEmbed (m n : ℕ) :
    Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m + n)) :=
  (finSumFinEquiv.permCongrHom.toMonoidHom).comp (Equiv.Perm.sumCongrHom (Fin m) (Fin n))

/-- The induction product `f ∘ g = ind_{𝔖_m × 𝔖_n}^{𝔖_{m+n}} (f × g)` of `f ∈ CF^m` and
`g ∈ CFⁿ` (p. 352), `(f × g)(u, v) = f(u) g(v)`. -/
@[enumerative_combinatorics "def_7_18_p352_induction_product"]
def inductionProduct {m n : ℕ} (f : Equiv.Perm (Fin m) → ℚ) (g : Equiv.Perm (Fin n) → ℚ) :
    Equiv.Perm (Fin (m + n)) → ℚ :=
  indClassFun (youngEmbed m n) fun p => f p.1 * g p.2

/-- `η^α`, the character of the induced representation `1_{𝔖_α}^{𝔖ₙ}` (p. 353): the trivial
character of the Young subgroup `𝔖_α` induced to `𝔖ₙ`. -/
@[enumerative_combinatorics "def_7_18_p353_eta"]
def eta {n : ℕ} (α : Composition n) : Equiv.Perm (Fin n) → ℚ := by
  classical exact indClassFun (youngSubgroup α).subtype fun _ => 1

/-- The virtual characters `Rⁿ` of `𝔖ₙ` (pp. 353-354): the functions `𝔖ₙ → ℚ` that are a
difference `χ_V - χ_W` of the characters of two finite-dimensional complex representations. -/
@[enumerative_combinatorics "def_7_18_p353_virtual_characters"]
def virtualCharacters (n : ℕ) : Set (Equiv.Perm (Fin n) → ℚ) :=
  {f | ∃ V W : FDRep ℂ (Equiv.Perm (Fin n)), ∀ w, (f w : ℂ) = V.character w - W.character w}

/-- `χ^λ` as a function on `𝔖ₙ` (p. 354): `χ^λ(w) = χ^λ(ρ(w))`, `ρ(w)` the cycle type of `w`. -/
@[enumerative_combinatorics "def_7_18_p354_chi_perm"]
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
@[enumerative_combinatorics "def_7_19_p356_qsym_deg"]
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
@[enumerative_combinatorics "def_7_19_p358_x_pow_f"]
def funSetGF {X : Type*} [Fintype X] (A : Set (X → ℕ)) : MvPowerSeries ℕ R :=
  fun d => (Nat.card {f : X → ℕ // f ∈ A ∧ funContent f = d} : R)

end QSym

/-! ### Reverse compatible functions and reverse `(P, ω)`-partitions (pp. 358-360) -/

section ReversePartitions

/-- `f : [n] → β` is reverse `π`-compatible (p. 358): `f(π_1) ≤ ⋯ ≤ f(π_n)`, and
`f(π_i) < f(π_{i+1})` whenever `π_i > π_{i+1}`. -/
@[enumerative_combinatorics "def_7_19_p358_reverse_compatible"]
def IsReverseCompatible {n : ℕ} {β : Type*} [LinearOrder β] (π : Equiv.Perm (Fin n))
    (f : Fin n → β) : Prop :=
  (∀ a b : Fin n, b.val = a.val + 1 → f (π a) ≤ f (π b)) ∧
    ∀ a b : Fin n, b.val = a.val + 1 → π b < π a → f (π a) < f (π b)

/-- `S^r_π`, the reverse `π`-compatible functions `[n] → ℕ` (p. 358; the book's `ℙ`, shifted). -/
@[enumerative_combinatorics "def_7_19_p358_reverse_compatible"]
def reverseCompatSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Set (Fin n → ℕ) :=
  {f | IsReverseCompatible π f}

variable {α : Type*} [PartialOrder α] {p : ℕ}

/-- A reverse `(P, ω)`-partition (p. 359), `ω` a labeling of `P`: `σ : P → ℕ` (the book's `ℙ`,
shifted) with (R1) `s ≤ t ⇒ σ(s) ≤ σ(t)` and (R2) `s < t`, `ω(s) > ω(t) ⇒ σ(s) < σ(t)`. -/
@[enumerative_combinatorics "def_7_19_p359_reverse_pomega_partition"]
def IsReversePOmegaPartition (ω : α ≃ Fin p) (σ : α → ℕ) : Prop :=
  Monotone σ ∧ ∀ s t, s < t → ω t < ω s → σ s < σ t

variable (R : Type*) [CommRing R]

/-- `K_{P,ω}(x) = ∑_σ x^σ`, the sum over the reverse `(P, ω)`-partitions (p. 360). -/
@[enumerative_combinatorics "def_7_19_p360_K_P_omega"]
def reversePOmegaGF [Fintype α] (ω : α ≃ Fin p) : MvPowerSeries ℕ R :=
  funSetGF R {σ | IsReversePOmegaPartition ω σ}

end ReversePartitions

/-! ### The poset `P_{λ/μ}` and the Schur labeling (p. 360) -/

section SkewPoset

/-- `P_{λ/μ}` (p. 360): the cells of `λ/μ` (`0`-indexed `(row, column)`), ordered
componentwise. -/
@[enumerative_combinatorics "def_7_19_p360_skew_poset"]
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
@[enumerative_combinatorics "def_7_19_p360_schur_labeling"]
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
@[enumerative_combinatorics "def_7_19_p361_skew_syt"]
abbrev SkewStandardYoungTableau (lam mu : YoungDiagram) : Type :=
  {T : SkewSemistandardYoungTableau lam mu // IsSkewStandardTableau T}

/-- There are finitely many standard Young tableaux of shape `λ/μ`. -/
theorem finite_skewStandardYoungTableau (lam mu : YoungDiagram) :
    Finite (SkewStandardYoungTableau lam mu) := by
  have hlt (T : SkewStandardYoungTableau lam mu) {c : ℕ × ℕ} (hc : c ∈ lam.cells \ mu.cells) :
      T.1 c.1 c.2 < (lam.cells \ mu.cells).card := by
    have hpos : 0 < T.1.content (T.1 c.1 c.2) :=
      Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, rfl⟩⟩
    have hones (N k : ℕ) : onesExp N k = if k < N then 1 else 0 := by
      simp [onesExp, Finsupp.finsetSum_apply, single_apply]
    rw [T.2, hones] at hpos
    by_contra h
    rw [if_neg h] at hpos
    exact lt_irrefl 0 hpos
  refine Finite.of_injective (fun (T : SkewStandardYoungTableau lam mu) (c : lam.cells) =>
    (⟨min (T.1 c.1.1 c.1.2) (lam.cells \ mu.cells).card,
      Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin ((lam.cells \ mu.cells).card + 1))) ?_
  intro T T' h
  apply Subtype.ext
  apply DFunLike.coe_injective
  funext i j
  by_cases hc : (i, j) ∈ lam.cells \ mu.cells
  · have h1 := hlt T hc
    have h2 := hlt T' hc
    have := congrArg Fin.val (congrFun h ⟨(i, j), (Finset.mem_sdiff.1 hc).1⟩)
    simp only at this
    rwa [min_eq_left h1.le, min_eq_left h2.le] at this
  · have hz : (i, j) ∉ lam ∨ (i, j) ∈ mu := by
      rw [Finset.mem_sdiff, not_and_or, not_not] at hc
      exact hc
    exact (T.1.zeros' hz).trans (T'.1.zeros' hz).symm

instance (lam mu : YoungDiagram) : Finite (SkewStandardYoungTableau lam mu) :=
  finite_skewStandardYoungTableau lam mu

instance (lam mu : YoungDiagram) : Fintype (SkewStandardYoungTableau lam mu) :=
  Fintype.ofFinite _

/-- The descent set `D(T)` of a standard tableau of shape `λ/μ` (p. 361), `1`-based: the `i`
such that `i + 1` lies in a lower row than `i` (in our entries: `i` lower than `i - 1`). -/
@[enumerative_combinatorics "def_7_19_p361_skew_syt_descent"]
def skewSytDescentSet (T : SkewStandardYoungTableau lam mu) : Finset ℕ :=
  (range (lam.cells \ mu.cells).card).filter fun i => 1 ≤ i ∧
    ∃ c ∈ lam.cells \ mu.cells, ∃ d ∈ lam.cells \ mu.cells,
      T.1 c.1 c.2 + 1 = i ∧ T.1 d.1 d.2 = i ∧ c.1 < d.1

/-- `maj(T) = ∑_{i ∈ D(T)} i` (p. 363). -/
@[enumerative_combinatorics "def_7_19_p363_syt_maj"]
def sytMaj (T : SkewStandardYoungTableau lam mu) : ℕ :=
  ∑ i ∈ skewSytDescentSet T, i

/-- `d(T) = #D(T)`, the number of descents (p. 364). -/
@[enumerative_combinatorics "def_7_19_p364_syt_des"]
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
@[enumerative_combinatorics "def_7_20_p365_shape"]
def numRows : ℕ := π.shape.colLen 0

/-- The number of columns `ℓ₂(π)` of a plane partition (p. 365): the number of nonzero columns,
the largest part `λ₁` of its shape `λ`. -/
@[enumerative_combinatorics "def_7_20_p365_shape"]
def numCols : ℕ := π.shape.rowLen 0

/-- A plane partition `σ` is symmetric (p. 369) if `σ_{ij} = σ_{ji}` for all `i, j`. -/
@[enumerative_combinatorics "def_7_20_p369_symmetric"]
def IsSymmetric : Prop := ∀ i j : ℕ, π.toFinsupp (i, j) = π.toFinsupp (j, i)

/-- The diagram `D(π) = {(i, j, k) ∈ ℙ³ : 1 ≤ k ≤ π_{ij}}` of a plane partition (p. 371), in
`0`-based coordinates: `(i, j, k)` with `k < π_{i+1, j+1}`. -/
@[enumerative_combinatorics "def_7_21_p371_diagram"]
def diagram : Set (ℕ × ℕ × ℕ) := {p | p.2.2 < π.toFinsupp (p.1, p.2.1)}

end PlanePartition

/-- `𝒫(r, c)` (p. 365): the plane partitions with at most `r` rows and at most `c` columns. -/
@[enumerative_combinatorics "def_7_20_p365_rows_cols"]
def planePartitionsRC (r c : ℕ) : Set PlanePartition :=
  {π | π.numRows ≤ r ∧ π.numCols ≤ c}

/-- `𝒫(r)` (p. 369): the plane partitions with at most `r` rows. -/
@[enumerative_combinatorics "def_7_20_p369_rows"]
def planePartitionsR (r : ℕ) : Set PlanePartition := {π | π.numRows ≤ r}

/-- `𝒮(r)` (p. 369): the symmetric plane partitions with at most `r` rows. -/
@[enumerative_combinatorics "def_7_20_p369_symmetric"]
def symmPlanePartitionsR (r : ℕ) : Set PlanePartition := {π | π.IsSymmetric ∧ π.numRows ≤ r}

/-- The box `B(r, c, t) = [r] × [c] × [t] ⊆ ℙ³` (p. 372), in `0`-based coordinates. A plane
partition `π` is contained in it, `π ⊆ B(r, c, t)`, when `π.diagram ⊆ box r c t`. -/
@[enumerative_combinatorics "def_7_21_p372_box"]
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
@[enumerative_combinatorics "def_7_23_p383_border_strip"]
def borderStrip {n : ℕ} (α : Composition n) : YoungDiagram × YoungDiagram :=
  (diagramOfRowLens ((List.range α.length).map fun k => (α.blocks.take (k + 1)).sum - k),
    diagramOfRowLens ((List.range α.length).map fun k => (α.blocks.take k).sum - k))

/-! ### Increasing and decreasing subsequences (pp. 386, 389) -/

section Subsequences

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A word `w` has an increasing subsequence of length `k` (p. 386): positions
`i₁ < ⋯ < i_k` with `w i₁ < ⋯ < w i_k`. -/
@[enumerative_combinatorics "def_7_23_p386_subsequence"]
def HasIncreasingSubseq (w : Fin n → α) (k : ℕ) : Prop :=
  ∃ f : Fin k → Fin n, (∀ a b, a < b → f a < f b) ∧ ∀ a b, a < b → w (f a) < w (f b)

/-- Having an increasing subsequence of length `k` is decidable. -/
instance (w : Fin n → α) (k : ℕ) : Decidable (HasIncreasingSubseq w k) := by
  unfold HasIncreasingSubseq; infer_instance

/-- `is(w)`, the length of the longest increasing subsequence of `w` (p. 386). -/
@[enumerative_combinatorics "def_7_23_p386_subsequence"]
def lisLength (w : Fin n → α) : ℕ := Nat.findGreatest (HasIncreasingSubseq w) n

/-- `ds(w)`, the length of the longest decreasing subsequence of `w` (p. 389), through
Chapter 1's `HasDecreasingSubseq`. -/
@[enumerative_combinatorics "def_7_23_p389_ds"]
def ldsLength (w : Fin n → α) : ℕ := Nat.findGreatest (HasDecreasingSubseq w) n

/-- The length of the longest increasing subsequence of `w` whose last term is at position `k`
(p. 386). -/
@[enumerative_combinatorics "def_7_23_p386_r"]
def lisEndingAt (w : Fin n → α) (k : Fin n) : ℕ := by
  classical exact Nat.findGreatest (fun l => ∃ f : Fin (l + 1) → Fin n,
    StrictMono f ∧ StrictMono (w ∘ f) ∧ f (Fin.last l) = k) n + 1

/-- The length of the longest subsequence of `w` that is a union of `i` increasing subsequences
(p. 387): the largest `#s` over the sets `s` of positions that are a union of `i` sets, on each
of which `w` is strictly increasing (some of them may be empty). -/
@[enumerative_combinatorics "def_7_23_p387_union_length"]
def maxIncUnionLength (w : Fin n → α) (i : ℕ) : ℕ := by
  classical exact ((univ : Finset (Finset (Fin n))).filter fun s =>
    ∃ f : Fin i → Finset (Fin n), (∀ j, StrictMonoOn w (f j : Set (Fin n))) ∧
      s = univ.biUnion f).sup card

/-- The length of the longest subsequence of `w` that is a union of `i` decreasing subsequences
(p. 389). -/
@[enumerative_combinatorics "def_7_23_p387_union_length"]
def maxDecUnionLength (w : Fin n → α) (i : ℕ) : ℕ := by
  classical exact ((univ : Finset (Finset (Fin n))).filter fun s =>
    ∃ f : Fin i → Finset (Fin n), (∀ j, StrictAntiOn w (f j : Set (Fin n))) ∧
      s = univ.biUnion f).sup card

end Subsequences

/-- `r_i(w)` (p. 386): the rightmost value `j` of `w` (in our values, `0, …, n - 1`) such that
the longest increasing subsequence of `w` ending at `j` has length `i`; `⊥` ("undefined") when
there is none, i.e. for `i = 0` or `i > is(w)`. -/
@[enumerative_combinatorics "def_7_23_p386_r"]
def rTerm {n : ℕ} (w : Equiv.Perm (Fin n)) (i : ℕ) : WithBot ℕ :=
  ((univ.filter fun k => lisEndingAt (⇑w) k = i).max).map fun k => ((w k : Fin n) : ℕ)

/-! ### The shape of a permutation (p. 387) -/

/-- `sh(w)` (p. 387): the shape of the insertion tableau `P` (equivalently of `Q`) of
`w →RSK (P, Q)`. -/
@[enumerative_combinatorics "def_7_23_p387_shape"]
noncomputable def rskShape {n : ℕ} (w : Equiv.Perm (Fin n)) : YoungDiagram :=
  diagramOfRowLens ((rsk (permNatMatrix w)).1.map List.length)

/-! ### Column insertion (p. 388) -/

/-- A tableau given by its rows (top row first) with distinct entries (p. 388): every row is
nonempty and strictly increasing, the rows weakly decrease in length, the columns strictly
increase downward, and no entry occurs twice. -/
@[enumerative_combinatorics "def_7_23_p388_distinct_tableau"]
def IsDistinctTableau (T : List (List ℕ)) : Prop :=
  T.flatten.Nodup ∧ (∀ r ∈ T, r ≠ [] ∧ r.Pairwise (· < ·)) ∧
    (T.map List.length).Pairwise (· ≥ ·) ∧
    ∀ i j, j < (T.getD (i + 1) []).length →
      (T.getD i []).getD j 0 < (T.getD (i + 1) []).getD j 0

/-- Column insertion `k → T` (p. 388): row insertion with the roles of rows and columns
interchanged, `(k → T) = (Tᵗ ← k)ᵗ` (the transpose of a row list is `List.transpose`). -/
@[enumerative_combinatorics "def_7_23_p388_column_insertion"]
def colInsert (k : ℕ) (T : List (List ℕ)) : List (List ℕ) :=
  (rowInsert T.transpose k).transpose

end YoungTableauBorderStrip

section SymmetricFunctionPowerSums

open MvPowerSeries Finset

/-- `R_{λμ}` ((7.14)-(7.15), p. 297): the number of ordered partitions `(B_1, …, B_k)` of
`[ℓ(λ)]`, `k = ℓ(μ)`, with `μ_j = ∑_{i ∈ B_j} λ_i` for every `j`. An ordered partition is
encoded by the map sending `i` to the index of its block; the blocks are nonempty because every
part `μ_j` is positive. -/
@[enumerative_combinatorics "def_7_7_p297_ordered_partition_count"]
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
@[enumerative_combinatorics "def_7_10_p313_lattice_permutation"]
def latticeWords {n : ℕ} (lam : n.Partition) : Set (Fin n → ℕ) :=
  {a | (∀ i : ℕ, #{k | a k = i} = partitionPart lam i) ∧
    ∀ j ≤ n, ∀ i : ℕ,
      #{k : Fin n | (k : ℕ) < j ∧ a k = i + 1} ≤ #{k : Fin n | (k : ℕ) < j ∧ a k = i}}

/-- The lattice paths of Proposition 7.10.3(e) (p. 313): sequences `0 = v₀, v₁, …, vₙ` of
lattice points, `vₙ = (λ₁, λ₂, …)` (coordinate `i` of `vₙ` is `partitionPart λ i`), each step a
unit coordinate vector, every `v_k` in the cone `x₁ ≥ x₂ ≥ ⋯ ≥ 0`. Coordinates are `0`-indexed,
points are finitely supported vectors `ℕ →₀ ℕ`; coordinates beyond `ℓ(λ)` stay `0`. -/
@[enumerative_combinatorics "def_7_10_p313_cone_paths"]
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
@[enumerative_combinatorics "def_7_14_p332_tableau_transpose"]
def ssytCols {ν : YoungDiagram} (T : SemistandardYoungTableau ν) : List (List ℕ) :=
  ν.transpose.rowLens.mapIdx fun j l => (List.range l).map fun i => T i j

/-! ### `ω_y` and Lemma 7.14.4 -/

section OmegaY

variable (R : Type*) [CommRing R]

/-- The coefficient of `x^α` in a series `F` in the two alphabets `x, y`, a series in `y`
(written in the variables of `MvPowerSeries ℕ R`): its coefficient of `y^β` is that of
`x^α y^β` in `F`. -/
@[enumerative_combinatorics "def_7_14_p332_omega_y"]
def coeffX (α : ℕ →₀ ℕ) (F : MvPowerSeries (ℕ ⊕ ℕ) R) : MvPowerSeries ℕ R :=
  fun β => coeff (Finsupp.sumElim α β) F

/-- `ω_y`, `ω` acting on the `y` variables only, the `x_i` regarded as constants (p. 332), read
coefficientwise in `x`: the coefficient of `x^α y^β` in `ω_y F` is the coefficient of `y^β` in
`ω` applied to the `x^α`-coefficient `coeffX α F` of `F`. -/
@[enumerative_combinatorics "def_7_14_p332_omega_y"]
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
@[enumerative_combinatorics "def_7_13_p328_local_rules"]
def localRule (lam mu nu : ℕ →₀ ℕ) (x : Bool) : ℕ →₀ ℕ :=
  if x then lam + single 0 1
  else if mu = nu then mu + (mu - lam).mapDomain Nat.succ
  else mu ⊔ nu

/-- Whether the square of the `n × n` array of `w ∈ 𝔖_n` with lower left corner `(i, j)` (row `i`
from the bottom, column `j` from the left, `0`-based) holds an `X` (p. 327): the `X` of column `j`
sits in the `w j`-th square from the bottom (`0`-based), the book's `X` in the `w_{j+1}`-th square
of column `j + 1`. -/
@[enumerative_combinatorics "def_7_13_p328_growth_diagram"]
def hasX {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) : Bool :=
  if h : j < n then decide ((w ⟨j, h⟩ : ℕ) = i) else false

/-- The growth diagram `𝒢_w` of `w ∈ 𝔖_n` (pp. 327-328): `growthDiagram w i j` is the book's
`ν(i, j)`, the partition (as a row-length vector) labelling the corner in row `i` from the bottom
and column `j` from the left. The bottom row (`i = 0`) and left column (`j = 0`) are labelled `∅`,
and the upper right corner of the square with lower left corner `(i, j)` is labelled by the local
rules (L1)-(L4) from the labels `ν(i, j)`, `ν(i + 1, j)`, `ν(i, j + 1)` of its other corners. The
book uses the labels for `i, j ≤ n`; the recursion also runs beyond. -/
@[enumerative_combinatorics "def_7_13_p328_growth_diagram"]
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
@[enumerative_combinatorics "def_7_13_p328_growth_tableaux"]
def tabOfChain (c : ℕ → (ℕ →₀ ℕ)) (m : ℕ) : List (List ℕ) :=
  ((List.range m).map fun r => (List.range m).filter fun k => decide (c (k + 1) r ≠ c k r)).filter
    fun l => !l.isEmpty

/-- `P_w` (p. 328): the standard tableau of the chain `∅ = λ⁰ ⊂ λ¹ ⊂ ⋯ ⊂ λⁿ` of the labels
`λ^i = ν(i, n)` of the rightmost column of the growth diagram, as a list of rows. -/
@[enumerative_combinatorics "def_7_13_p328_growth_tableaux"]
def growthP {n : ℕ} (w : Equiv.Perm (Fin n)) : List (List ℕ) :=
  tabOfChain (fun i => growthDiagram w i n) n

/-- `Q_w` (p. 328): the standard tableau of the chain `∅ = μ⁰ ⊂ μ¹ ⊂ ⋯ ⊂ μⁿ` of the labels
`μ^j = ν(n, j)` of the top row of the growth diagram, as a list of rows. -/
@[enumerative_combinatorics "def_7_13_p328_growth_tableaux"]
def growthQ {n : ℕ} (w : Equiv.Perm (Fin n)) : List (List ℕ) :=
  tabOfChain (fun j => growthDiagram w n j) n

end

end YoungTableauGrowth

section YoungTableauInversionPoset

open Finset

/-! ### The inversion poset -/

/-- The two-line array `w_A = (u / v)` of `A` has distinct `u_i`'s and distinct `v_j`'s (p. 325).
Equivalently, `A` is a `(0,1)`-matrix with at most one `1` in each row and each column. -/
@[enumerative_combinatorics "def_7_13_p325_inversion_poset"]
def HasDistinctTwoLineEntries (A : ℕ × ℕ →₀ ℕ) : Prop :=
  ((twoLineArray A).map Prod.fst).Nodup ∧ ((twoLineArray A).map Prod.snd).Nodup

/-- The strict order of the inversion poset (p. 325): `ab < cd` if `a < c` and `b < d`. -/
@[enumerative_combinatorics "def_7_13_p325_inversion_poset"]
def InvLT (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∧ p.2 < q.2

instance InvLT.instDecidable (p q : ℕ × ℕ) : Decidable (InvLT p q) := by
  unfold InvLT; infer_instance

/-- The vertices of the inversion poset `I(A)` (p. 325): the columns `ab` of the two-line array
`w_A`, i.e. the positions `(a, b)` of the nonzero entries of `A`. The order is `InvLT`. -/
@[enumerative_combinatorics "def_7_13_p325_inversion_poset"]
def InversionPoset (A : ℕ × ℕ →₀ ℕ) : Type := {p : ℕ × ℕ // p ∈ A.support}

/-- The partial order of the inversion poset `I(A)` (p. 325): `ab < cd` if and only if `a < c`
and `b < d`, and `ab ≤ cd` if `ab = cd` or `ab < cd`. -/
@[enumerative_combinatorics "def_7_13_p325_inversion_poset"]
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
@[enumerative_combinatorics "def_7_13_p325_antichains"]
def invMinimals (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.filter fun p => ∀ q ∈ T, ¬ InvLT q p

/-- `I - I₁ - ⋯ - Iᵢ` (p. 325), with `invRemaining S 0 = S`. -/
@[enumerative_combinatorics "def_7_13_p325_antichains"]
def invRemaining (S : Finset (ℕ × ℕ)) : ℕ → Finset (ℕ × ℕ)
  | 0 => S
  | i + 1 => invRemaining S i \ invMinimals (invRemaining S i)

/-- The antichain `I_{i+1}` of the inversion poset on `S` (p. 325): the set of minimal elements of
`I - I₁ - ⋯ - Iᵢ`. For `S = A.support` these are the antichains of `I(A)`. -/
@[enumerative_combinatorics "def_7_13_p325_antichains"]
def invLayer (S : Finset (ℕ × ℕ)) (i : ℕ) : Finset (ℕ × ℕ) := invMinimals (invRemaining S i)

/-- The number `d` of nonempty antichains `I₁, …, I_d` (p. 325). Every layer is empty from the
`(#S + 1)`-st on, and the nonempty ones are `I₁, …, I_d`. -/
@[enumerative_combinatorics "def_7_13_p325_antichains"]
def numInvLayers (S : Finset (ℕ × ℕ)) : ℕ :=
  ((Finset.range (S.card + 1)).filter fun i => (invLayer S i).Nonempty).card

/-- The labelling (7.48) of the antichain `I_{i+1}`: its elements `(u_{i1}, v_{i1}), …,
(u_{in_i}, v_{in_i})` listed in lexicographic order, which is the order of increasing `u`. -/
@[enumerative_combinatorics "def_7_13_p325_antichains"]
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
@[enumerative_combinatorics "def_7_22_p379_weak_rpp", ext]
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
@[enumerative_combinatorics "def_7_22_p379_weak_rpp"]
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
@[enumerative_combinatorics "def_7_24_1"]
def augCycleIndicator (K : Finset (Equiv.Perm S)) : MvPowerSeries ℕ R :=
  ∑ w ∈ K, psumPartFun R w.partition

/-- The cycle indicator `Z_K = (1/#K) Z̃_K` of a set `K` of permutations of `S`
(Definition 7.24.1, p. 390). For `K = ∅`, where the book's `1/#K` is undefined, it is `0`. -/
@[enumerative_combinatorics "def_7_24_1"]
def cycleIndicatorOf (K : Finset (Equiv.Perm S)) : MvPowerSeries ℕ ℚ :=
  (K.card : ℚ)⁻¹ • augCycleIndicator ℚ K

end CycleIndicator

/-! ### Colorings and the pattern inventory (pp. 391-392) -/

/-- The pattern inventory `F_G = ∑_{𝒪 ∈ X^S/G} x^𝒪` of a permutation group `G` of `S`
(p. 392), defined coefficientwise: the coefficient of `x^d` is the number of orbits of `G` on
the colorings `S → ℕ` that contain a coloring of weight `x^d`. The action is `arrowAction`,
`(w • f)(s) = f(w⁻¹ s)`; the book's `(w · f)(s) = f(w · s)` has the same orbits. -/
@[enumerative_combinatorics "def_7_24_p392_pattern_inventory"]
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
@[enumerative_combinatorics "def_7_11_p316_insert_word"]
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
    (h : toLex c < toLex d) : lexRank s c < lexRank s d := by
  refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · simpa using hsub (mem_filter.2 ⟨hc, h⟩)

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
@[enumerative_combinatorics "def_7_23_p387_reading_word"]
def readingWord (T : List (List ℕ)) : List ℕ := T.reverse.flatten

/-- An elementary Knuth move: for letters `a < b < c`, replace the factor `b c a` by `b a c`,
or the factor `a c b` by `c a b`, anywhere in a word. -/
@[enumerative_combinatorics "def_7_23_p387_knuth_move"]
def KnuthMove (u v : List ℕ) : Prop :=
  ∃ x y : List ℕ, ∃ a b c : ℕ, a < b ∧ b < c ∧
    ((u = x ++ [b, c, a] ++ y ∧ v = x ++ [b, a, c] ++ y) ∨
      (u = x ++ [a, c, b] ++ y ∧ v = x ++ [c, a, b] ++ y))

/-- Knuth equivalence: the equivalence relation generated by the elementary Knuth moves. -/
@[enumerative_combinatorics "def_7_23_p387_knuth_equiv"]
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
@[enumerative_combinatorics "def_7A1_2_p419_skew_filling", ext]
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
@[enumerative_combinatorics "def_7A1_1_5"]
def readingWord (F : SkewFilling) : List ℕ :=
  (List.range (F.cells.sup Prod.fst + 1)).reverse.flatMap fun i =>
    ((List.range (F.cells.sup Prod.snd + 1)).filter fun j => decide ((i, j) ∈ F.cells)).map
      fun j => F.entry (i, j)

/-- A tableau has a straight shape (p. 415) if its shape is a Young diagram: its cells form a
lower set of `ℕ × ℕ`. -/
@[enumerative_combinatorics "def_7A1_1_p415_straight_shape"]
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
@[enumerative_combinatorics "def_7A1_2_p419_skew_filling"]
def IsSkewShape (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ lam mu : YoungDiagram, mu ≤ lam ∧ S = lam.cells \ mu.cells

/-- A box marked `•` (Definition A1.2.1, pp. 419-420) for the skew shape `S`: a box `b ∉ S` whose
lower or right edge is shared with a box of `S`, such that `{b} ∪ S` is a skew shape. -/
@[enumerative_combinatorics "def_7A1_2_1"]
def IsInnerBox (S : Finset (ℕ × ℕ)) (b : ℕ × ℕ) : Prop :=
  b ∉ S ∧ ((b.1 + 1, b.2) ∈ S ∨ (b.1, b.2 + 1) ∈ S) ∧ IsSkewShape (insert b S)

/-- A box marked `∘` (Definition A1.2.1, pp. 419-420) for the skew shape `S`: a box `b ∉ S` whose
upper or left edge is shared with a box of `S`, such that `{b} ∪ S` is a skew shape. -/
@[enumerative_combinatorics "def_7A1_2_1"]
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
@[enumerative_combinatorics "def_7A1_2_p420_jdt_slide"]
def jdtSlide (F : SkewFilling) (b : ℕ × ℕ) : SkewFilling :=
  SkewFilling.mk' ((insert b F.cells).erase (slideHole F b)) (slideRun F b).2

/-- `G` is obtained from `F` by one jeu de taquin slide into a box marked `•` or `∘`. -/
def IsJdtSlide (F G : SkewFilling) : Prop :=
  ∃ b, (IsInnerBox F.cells b ∨ IsOuterBox F.cells b) ∧ G = jdtSlide F b

/-- Jeu de taquin equivalence `T ~jdt T'` (Definition A1.2.2, p. 420): `T'` is obtained from `T`
by a sequence of jeu de taquin slides. -/
@[enumerative_combinatorics "def_7A1_2_2"]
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
@[enumerative_combinatorics "def_7A1_2_p421_rectification"]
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
@[enumerative_combinatorics "def_7A2_p440_polynomial_rep"]
def IsPolynomialRep (ρ : Representation ℂ (GL (Fin n) ℂ) V) : Prop :=
  ∀ (v : V) (f : Module.Dual ℂ V), ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ g : GL (Fin n) ℂ, f (ρ g v) = MvPolynomial.eval (glEntries g) p

/-- The defining representation of `GL(n, ℂ)` (Example A2.2, p. 441): `φ(A) = A`, acting on
`ℂ^n` by matrix multiplication. -/
@[enumerative_combinatorics "def_7A2_p441_defining_rep"]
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
@[enumerative_combinatorics "def_7A2_p442_weight_multiset"]
def IsWeightMultiset [FiniteDimensional ℂ V] (ρ : Representation ℂ (GL (Fin n) ℂ) V)
    (M : Multiset (Fin n →₀ ℤ)) : Prop :=
  ∀ (g : GL (Fin n) ℂ) (θ : Fin n → ℂˣ), AreEigenvalues (g : Matrix (Fin n) (Fin n) ℂ) θ →
    (LinearMap.charpoly (ρ g)).roots = M.map (monoEval θ)

/-- The weight space of weight `a ∈ ℤ^n` of the diagonal torus in a representation `φ`: the
vectors `v` with `φ(diag θ) v = θ^a v` for every `θ ∈ (ℂ*)^n`. -/
@[enumerative_combinatorics "def_7A2_p442_torus_weight_space"]
def torusWeightSpace (ρ : Representation ℂ (GL (Fin n) ℂ) V) (a : Fin n →₀ ℤ) :
    Submodule ℂ V :=
  ⨅ θ : Fin n → ℂˣ, Module.End.eigenspace (ρ (diagGL θ)) (monoEval θ a)

open Classical in
/-- The character `char φ` of a representation `φ` of `GL(n, ℂ)` ((A2.153), p. 442): the Laurent
polynomial `∑_a (dim V_a) x^a`, `V_a` the weight space of weight `a` of the diagonal torus. For a
rational `φ` the weights, counted with these dimensions, form the multiset `M_φ` of
Proposition A2.3, so this is the book's `∑_{x^a ∈ M_φ} x^a`. (Only finitely many `V_a` are nonzero
when `V` is finite-dimensional; the `0` branch is never taken.) -/
@[enumerative_combinatorics "def_7A2_p442_character"]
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
@[enumerative_combinatorics "def_7A1_1_3"]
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
@[enumerative_combinatorics "def_7A1_2_p419_tableau"]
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
@[enumerative_combinatorics "def_7A1_2_p419_tableau"]
def IsStandard (F : SkewFilling) : Prop :=
  F.IsTableau ∧ F.cells.image F.entry = range F.cells.card

/-- A row list `T` (Chapter 7's tableaux, e.g. the output of `rsk`; top row first) as a filling:
the cell `(i, j)` holds the `j`-th entry of the `i`-th row, for `i` less than the number of rows
and `j` less than the length of row `i`. -/
@[enumerative_combinatorics "def_7A1_2_p422_ofRows"]
def ofRows (T : List (List ℕ)) : SkewFilling :=
  mk' ((range T.length).biUnion fun i => (range (T.getD i []).length).image fun j => (i, j))
    fun c => (T.getD c.1 []).getD c.2 0

/-- The transpose `Tᵗ` of a filling (p. 428): the cell `(i, j)` holds the entry of `(j, i)`. -/
@[enumerative_combinatorics "def_7A1_2_p428_transpose"]
def transpose (F : SkewFilling) : SkewFilling where
  cells := F.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding
  entry c := F.entry c.swap
  entry_eq_zero _ hc := F.entry_eq_zero _ fun h => hc (mem_map_equiv.mpr h)

end SkewFilling

/-- The skew tableau `T_w` of a permutation `w = w_1 ⋯ w_n` (p. 422): the letters `w_1, …, w_n`
on an antidiagonal, `w_1` in the bottom left, `w_n` in the top right. The `0`-indexed letter
`w k` sits in the cell `(n - 1 - k, k)`, so the reading word of `T_w` is the one-line word of
`w`. -/
@[enumerative_combinatorics "def_7A1_2_p422_T_w"]
def antidiagonalOfPerm {n : ℕ} (w : Equiv.Perm (Fin n)) : SkewFilling :=
  SkewFilling.mk' (univ.image fun k : Fin n => (n - 1 - (k : ℕ), (k : ℕ)))
    fun c => if h : c.2 < n then ((w ⟨c.2, h⟩ : Fin n) : ℕ) else 0

/-- The tableau after the first `k` slides of the sequence `bs` (p. 422): `F` slid into
`bs[0], …, bs[k - 1]` in turn (all of `bs` once `k ≥ bs.length`). -/
@[enumerative_combinatorics "def_7A1_2_p423_growth_diagram"]
def slideSeq (F : SkewFilling) (bs : List (ℕ × ℕ)) (k : ℕ) : SkewFilling :=
  (bs.take k).foldl jdtSlide F

/-- The shape at the vertex `(k, j)` of the jeu de taquin growth diagram (pp. 422-424) of the
tableau `F` of shape `λ/μ` and the slide sequence `bs`: after `k` slides, the inner shape
`μ \ {bs[0], …, bs[k - 1]}` together with the cells of the current tableau holding an entry
`< j` (the entries `0, …, j - 1`, the book's `1, …, j`). -/
@[enumerative_combinatorics "def_7A1_2_p423_growth_diagram"]
def jdtGrowth (mu : Finset (ℕ × ℕ)) (F : SkewFilling) (bs : List (ℕ × ℕ)) (k j : ℕ) :
    Finset (ℕ × ℕ) :=
  (mu \ (bs.take k).toFinset) ∪
    (slideSeq F bs k).cells.filter fun c => (slideSeq F bs k).entry c < j

/-- `bs` is a valid sequence of inner slides into the boxes of the Young diagram `μ` (p. 422):
each `bs[k]` is a box of `μ_k = μ \ {bs[0], …, bs[k - 1]}` whose removal leaves a Young diagram,
that is, a corner of `μ_k`. (A corner of `μ_k` with no box of the tableau to its right or below
it is allowed: the slide into it moves nothing.) -/
@[enumerative_combinatorics "def_7A1_2_p423_growth_diagram"]
def IsInnerSlideSeq (mu : Finset (ℕ × ℕ)) (bs : List (ℕ × ℕ)) : Prop :=
  ∀ k (h : k < bs.length), bs[k] ∈ mu \ (bs.take k).toFinset ∧
    IsLowerSet (((mu \ (bs.take k).toFinset).erase bs[k] : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))

/-- The (skew) tableau encoded by a chain of shapes `c 0 ⊆ c 1 ⊆ ⋯ ⊆ c m` (p. 423): the cells of
`c m \ c 0`, the cell added in the step from `c k` to `c (k + 1)` holding `k` (the book's
`k + 1`). The entry of a cell `x` is the number of `k < m` with `x ∉ c (k + 1)`. -/
@[enumerative_combinatorics "def_7A1_2_p423_growth_diagram"]
def ofChain (c : ℕ → Finset (ℕ × ℕ)) (m : ℕ) : SkewFilling :=
  SkewFilling.mk' (c m \ c 0) fun x => ((range m).filter fun k => x ∉ c (k + 1)).card

/-! ### The Schützenberger involution (Definition A1.2.8) -/

/-- The operator `Δ` (Definition A1.2.8, p. 425) on a standard tableau `Q` of straight shape:
remove the box `(0, 0)` holding the smallest entry, decrease the remaining entries by `1`, and
slide the resulting skew tableau into `(0, 0)`. -/
@[enumerative_combinatorics "def_7A1_2_8"]
def delta (Q : SkewFilling) : SkewFilling :=
  jdtSlide (SkewFilling.mk' (Q.cells.erase (0, 0)) fun c => Q.entry c - 1) (0, 0)

/-- The evacuation `evac(Q)` of a standard tableau `Q` of straight shape with `n` cells
(Definition A1.2.8, (A1.137), pp. 425-426): the tableau encoded by the chain of shapes
`∅, Δ^{n-1}(Q), …, Δ(Q), Q`, the `k`-th shape being that of `Δ^{n-k}(Q)`. -/
@[enumerative_combinatorics "def_7A1_2_8"]
def evac (Q : SkewFilling) : SkewFilling :=
  ofChain (fun k => (delta^[Q.cells.card - k] Q).cells) Q.cells.card

/-- The permutation `w^♯ = (n+1-w_n) ⋯ (n+1-w_1)` of `w = w_1 ⋯ w_n ∈ 𝔖_n` (p. 427), written as
`w^♯ = w_0 w w_0` with `w_0 = n (n - 1) ⋯ 1` the reversal `Fin.revPerm`; on `0`-indexed values,
`w^♯ k = n - 1 - w (n - 1 - k)`. -/
@[enumerative_combinatorics "def_7A1_2_p427_sharp"]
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
@[enumerative_combinatorics "def_7A1_3_p432_reverse_reading_word"]
def revReadingWord (T : SkewSemistandardYoungTableau lam mu) : List ℕ :=
  (SkewFilling.ofSkewSSYT T).readingWord.reverse

/-- A Littlewood-Richardson tableau (filling) of shape `λ/μ` and type `ν ⊢ n` (Example A1.3.4,
p. 432): a semistandard tableau of shape `λ/μ` and type `ν` whose reverse reading word is a lattice
permutation. The letter `k` (the book's `k + 1`) occurs `ν_{k+1}` times, so the reverse reading
word has exactly `n` letters and is read as a word `Fin n → ℕ`. -/
@[enumerative_combinatorics "def_7A1_3_p432_lr_tableau"]
def IsLRTableau {n : ℕ} (nu : n.Partition) (T : SkewSemistandardYoungTableau lam mu) : Prop :=
  (∀ k, T.content k = partitionPart nu k) ∧
    (fun i : Fin n => (revReadingWord T).getD i 0) ∈ latticeWords nu

/-! ### The partial sums `N_i` and the tableau `P_ν` -/

/-- The partial sums `N_i = ν_1 + ⋯ + ν_i` of the row lengths of a shape `ν` (p. 433), with
`N_0 = 0`. Row `i` of `P_ν` holds the entries `N_i, …, N_{i+1} - 1` (the book's
`N_i + 1, …, N_{i+1}`), and `N_{i+1} = N_i` once `i` is at least the number of rows. -/
@[enumerative_combinatorics "def_7A1_3_p433_N"]
def rowStart (nu : YoungDiagram) (i : ℕ) : ℕ :=
  ∑ r ∈ range i, nu.rowLen r

/-- The standard tableau `P_ν` of shape `ν` (p. 433), as a filling: the entries `0, 1, …, n - 1`
(the book's `1, …, n`) placed in the cells of `ν` row by row, beginning with the top row. -/
@[enumerative_combinatorics "def_7A1_3_p433_P_nu"]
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
    T.stdKey (i, j₁) < T.stdKey (i, j₂) := by
  rw [stdKey, stdKey, Prod.Lex.toLex_lt_toLex]
  rcases (T.row_weak' hj h₂ h₁).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hj⟩

/-- A cell of `λ/μ` below a cell of `λ/μ` in the same column has a larger key. -/
theorem stdKey_lt_of_col (T : SkewSemistandardYoungTableau lam mu) {i₁ i₂ j : ℕ}
    (hi : i₁ < i₂) (h₂ : (i₂, j) ∈ lam) (h₁ : (i₁, j) ∉ mu) :
    T.stdKey (i₁, j) < T.stdKey (i₂, j) := by
  rw [stdKey, stdKey, Prod.Lex.toLex_lt_toLex]
  exact Or.inl (T.col_strict' hi h₂ h₁)

/-- The number of cells of `s` with a smaller key than `c` is monotone in the key of `c`. -/
theorem card_filter_stdKey_le (T : SkewSemistandardYoungTableau lam mu)
    (s : Finset (ℕ × ℕ)) {c d : ℕ × ℕ} (h : T.stdKey c < T.stdKey d) :
    #{e ∈ s | T.stdKey e < T.stdKey c} ≤ #{e ∈ s | T.stdKey e < T.stdKey d} := by
  refine card_le_card fun e he => ?_
  simp only [mem_filter] at he ⊢
  exact ⟨he.1, he.2.trans h⟩

/-- The number of cells of `s` with a smaller key than `c` is strictly monotone on `s`. -/
theorem card_filter_stdKey_lt (T : SkewSemistandardYoungTableau lam mu)
    {s : Finset (ℕ × ℕ)} {c d : ℕ × ℕ} (hc : c ∈ s) (h : T.stdKey c < T.stdKey d) :
    #{e ∈ s | T.stdKey e < T.stdKey c} < #{e ∈ s | T.stdKey e < T.stdKey d} := by
  refine card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
  · simp only [mem_filter] at he ⊢
    exact ⟨he.1, he.2.trans h⟩
  · simpa using hsub (mem_filter.2 ⟨hc, h⟩)

/-- The standardization `st(L)` of a semistandard tableau `L` of shape `λ/μ` (Definition A1.3.5,
p. 433): the entries `k` of `L` (the book's `k + 1`) are replaced, from left to right within the
horizontal strip they form, by consecutive numbers following those used for the smaller entries.
The entry of a cell `c` of `λ/μ` is the number of cells `d` of `λ/μ` with
`(L d, column of d) < (L c, column of c)` lexicographically, and `0` off `λ/μ`. -/
@[enumerative_combinatorics "def_7A1_3_5"]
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
@[enumerative_combinatorics "def_7A1_3_p434_northwest"]
def IsWeaklyNW (a b : ℕ × ℕ) : Prop :=
  a.1 ≤ b.1 ∧ a.2 ≤ b.2

/-- A box `a` is (weakly) southwest of a box `b` (p. 434, "in a similar fashion"): `a` is in a
row below `b` or in the same row, and in a column to the left of `b` or in the same column. -/
@[enumerative_combinatorics "def_7A1_3_p434_northwest"]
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
@[enumerative_combinatorics "def_7A1_3_p436_bz_vectors"]
def bzL {N : ℕ} (r : ℕ) (lam : N.Partition) (i : ℕ) : ℕ :=
  partitionPart lam (r - i - 1) - partitionPart lam (r - i)

/-- The vectors `m` and `n` of (A1.151), p. 436: `m_i = μ_i - μ_{i+1}` for the book's indices
`i = 1, …, r - 1` (with `μ_j` = `partitionPart mu (j - 1)`); `n` is `bzM nu`. -/
@[enumerative_combinatorics "def_7A1_3_p436_bz_vectors"]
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
@[enumerative_combinatorics "def_7A1_3_10"]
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
@[enumerative_combinatorics "def_7A2_p440_rational_rep"]
def IsRationalRep (ρ : Representation ℂ (GL (Fin n) ℂ) V) : Prop :=
  ∀ (v : V) (f : Module.Dual ℂ V), ∃ p q : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ g : GL (Fin n) ℂ, MvPolynomial.eval (glEntries g) q ≠ 0 ∧
      f (ρ g v) * MvPolynomial.eval (glEntries g) q = MvPolynomial.eval (glEntries g) p

/-- The scalar matrix `αI ∈ GL(n, ℂ)` of `α ∈ ℂ*`. -/
def scalarGL (α : ℂˣ) : GL (Fin n) ℂ :=
  Units.map (Matrix.scalar (Fin n) : ℂ →+* Matrix (Fin n) (Fin n) ℂ).toMonoidHom α

/-- A representation `φ` of `GL(n, ℂ)` is homogeneous of degree `m ∈ ℤ` (p. 440):
`φ(αA) = α^m φ(A)` for all `α ∈ ℂ*` and `A ∈ GL(n, ℂ)`. -/
@[enumerative_combinatorics "def_7A2_p440_homogeneous"]
def IsHomogeneousRep (ρ : Representation ℂ (GL (Fin n) ℂ) V) (m : ℤ) : Prop :=
  ∀ (α : ℂˣ) (g : GL (Fin n) ℂ), ρ (scalarGL α * g) = ((α ^ m : ℂˣ) : ℂ) • ρ g

/-- A representation `φ` on `V` is completely reducible (p. 442): every subrepresentation `U` of
`V` has a complementary subrepresentation `U'`, `V = U ⊕ U'`. This is Mathlib's
`Representation.IsSemisimpleRepresentation ρ` (`ComplementedLattice (Subrepresentation ρ)`),
written out. -/
@[enumerative_combinatorics "def_7A2_p442_completely_reducible"]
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
@[enumerative_combinatorics "def_7A2_p442_symmetric_laurent"]
def IsSymmetricLaurent (χ : LaurentMv n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), AddMonoidAlgebra.domCongr ℂ ℂ (Finsupp.domCongr σ) χ = χ

/-- A Laurent polynomial is homogeneous of degree `m ∈ ℤ`: every monomial `x^a` occurring in it
has total degree `a_1 + ⋯ + a_n = m`. -/
@[enumerative_combinatorics "def_7A2_p442_homogeneous_laurent"]
def IsHomogeneousLaurent (χ : LaurentMv n) (m : ℤ) : Prop :=
  ∀ a : Fin n →₀ ℤ, AddMonoidAlgebra.coeff χ a ≠ 0 → ∑ i, a i = m

/-! ## Multiplicities -/

/-- The multiplicity of a representation `σ` (in the book, an irreducible one) in a
representation `φ` of the same group (p. 443): the dimension of the space `Hom_G(σ, φ)` of
intertwining maps from `σ` to `φ`. -/
@[enumerative_combinatorics "def_7A2_p443_multiplicity"]
def multiplicity {G W : Type*} [Monoid G] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) (ρ : Representation ℂ G V) : ℕ :=
  Module.finrank ℂ (σ.IntertwiningMap ρ)

/-! ## Representations of `SL(n, ℂ)` -/

/-- The restriction of a representation of `GL(n, ℂ)` to `SL(n, ℂ)` (p. 445). -/
@[enumerative_combinatorics "def_7A2_p445_restriction_sl"]
def restrictSL (ρ : Representation ℂ (GL (Fin n) ℂ) V) :
    Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V :=
  ρ.comp Matrix.SpecialLinearGroup.toGL

/-- The entries of `g ∈ SL(n, ℂ)`, as the point of `ℂ^{n × n}` at which polynomials in the matrix
entries are evaluated. -/
def slEntries (g : Matrix.SpecialLinearGroup (Fin n) ℂ) : Fin n × Fin n → ℂ :=
  fun ij => (g : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2

/-- A representation `σ` of `SL(n, ℂ)` on `V` is polynomial (p. 445): every matrix coefficient
`A ↦ f(σ(A) v)` (`v ∈ V`, `f ∈ V*`) is a polynomial in the entries of `A`. -/
@[enumerative_combinatorics "def_7A2_p445_polynomial_rep_sl"]
def IsPolynomialRepSL (σ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ) V) : Prop :=
  ∀ (v : V) (f : Module.Dual ℂ V), ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ g : Matrix.SpecialLinearGroup (Fin n) ℂ, f (σ g v) = MvPolynomial.eval (slEntries g) p

/-- A representation `σ` of `SL(n, ℂ)` on `V` is rational (p. 445): every matrix coefficient
`A ↦ f(σ(A) v)` is a rational function `p/q` of the entries of `A`, with `q` nonvanishing on all
of `SL(n, ℂ)`. -/
@[enumerative_combinatorics "def_7A2_p445_rational_rep_sl"]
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
@[enumerative_combinatorics "def_7A2_p445_xi_ring"]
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
@[enumerative_combinatorics "def_7A2_p445_sl_character"]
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
@[enumerative_combinatorics "def_7A2_p447_expand_pow"]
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
@[enumerative_combinatorics "def_7A2_6"]
noncomputable def plethysm (g f : MvPowerSeries ℕ ℚ) : MvPowerSeries ℕ ℚ :=
  fun d => ∑ᶠ k : ℕ, MvPowerSeries.coeff d (plethysmDeg k g f)

/-- The ℕ-linear combinations of Schur functions `s_λ` (Theorem A2.7, p. 448). -/
@[enumerative_combinatorics "def_7A2_p448_schur_nat_span"]
def schurNatSpan : AddSubmonoid (MvPowerSeries ℕ ℚ) :=
  AddSubmonoid.closure (Set.range (schurFun ℚ))

end SymmetricFunctionPlethysm

section SymmetricGroupCharacterWreath

open scoped TensorProduct

/-- The wreath product `𝔖_k § 𝔖_m`: the pairs `(f, v)` with `f : [m] → 𝔖_k` and `v ∈ 𝔖_m`,
with product `(f, v) (g, w) = (i ↦ f(i) g(v⁻¹ i), v w)`. -/
@[enumerative_combinatorics "def_7A2_p449_wreath"]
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
@[enumerative_combinatorics "def_7A2_p449_wreath"]
def wreathToPerm (k m : ℕ) : Wreath k m →* Equiv.Perm (Fin (k * m)) :=
  (Equiv.permCongrHom (wreathBlockEquiv k m)).toMonoidHom.comp (wreathProdHom k m)

/-- The composition `(k, k, …, k)` of `k m` with `m` parts. -/
@[enumerative_combinatorics "def_7A2_p449_wreath"]
def blockComposition (k m : ℕ) (hk : 0 < k) : Composition (k * m) where
  blocks := List.replicate m k
  blocks_pos h := (List.eq_of_mem_replicate h).symm ▸ hk
  blocks_sum := by simp [Nat.mul_comm]

variable {k m : ℕ}

/-- The representation `σ § ρ` of `𝔖_k § 𝔖_m` on `V^{⊗m} ⊗ W`:
`(f, v)·(x_1 ⊗ ⋯ ⊗ x_m ⊗ y) = (f(1)x_{v⁻¹(1)}) ⊗ ⋯ ⊗ (f(m)x_{v⁻¹(m)}) ⊗ (v·y)`. -/
@[enumerative_combinatorics "def_7A2_p449_wreath_rep"]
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
@[enumerative_combinatorics "def_7A2_p449_wreath_rep"]
noncomputable def wreathChar (σ : FDRep ℂ (Equiv.Perm (Fin k)))
    (ρ : FDRep ℂ (Equiv.Perm (Fin m))) (x : Wreath k m) : ℂ :=
  LinearMap.trace ℂ _ (wreathRep σ ρ x)

end SymmetricGroupCharacterWreath

end EnumerativeCombinatorics
