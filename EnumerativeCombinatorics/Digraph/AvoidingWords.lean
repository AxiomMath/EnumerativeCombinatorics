/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.TransferMatrix
public import EnumerativeCombinatorics.Digraph.Walk

/-!
# Words avoiding a set of factors

## Words avoiding a finite set of factors: the transfer-matrix reduction

For the proof of Proposition 4.7.8 (p. 578): if every word of `F` has length at most `m`, a word
of length `n + m` avoids `F` exactly when each of its `n + 1` windows of length `m` avoids `F`.
The word is then the same as a walk of length `n` in the digraph whose vertices are the words of
length `m` avoiding `F`, with an edge `x → y` when `y` is `x` shifted by one letter. Hence
`f(n + m)` is the sum of the entries of `Bⁿ` for the `0/1` adjacency matrix `B` of that digraph.

## Words avoiding cyclic factors as closed walks (proof of Proposition 4.7.8)

For a finite set `F` of words over `S` and `k` larger than every length in `F`, the words of
length `n ≥ 1` with no cyclic factor in `F` are in bijection with the closed walks of length `n`
in the digraph on the windows `Fin k → S` with an edge `v → v'` when `v` has no prefix in `F` and
`v'` is `v` shifted by one letter. A word `a` corresponds to the walk of its cyclic windows
`a_t a_{t+1} ⋯ a_{t+k-1}` (subscripts modulo `n`). Hence `g(n) = tr Bⁿ` for the `0/1` adjacency
matrix `B` of this digraph.

## Simple applications: words avoiding factors (Section 4.7.3)

Proposition 4.7.8 of Stanley, *Enumerative Combinatorics* Vol. 1: the number `f(n)` of words in
`Sⁿ` with no factor in `F` has a rational generating function, and the number `g(n)` of words with
no cyclic factor in `F` satisfies `∑_{n ≥ 1} g(n) λⁿ = -λ Q'(λ) / Q(λ)` for some `Q ∈ ℚ[λ]` with
`Q(0) = 1`; with cyclic factors allowed to wrap around the word, this holds for every `n ≥ 1`. The
small values `g(1) = 2`, `g(2) = 6` for the words over `[3]` avoiding `11` and `23` cyclically
(Example 4.7.6). The polynomial identity is stated with the denominator cleared:
`(∑_{n ≥ 1} g(n) λⁿ) · Q = -λ Q'`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {S : Type*}

/-- The window of length `m` of a word `a` of length `n + m` starting at position `t ≤ n`. -/
def wordWindow {n m : ℕ} (a : Fin (n + m) → S) (t : Fin (n + 1)) : Fin m → S :=
  fun i => a ⟨t + i, by have := t.isLt; have := i.isLt; omega⟩

/-- The window of `a` starting at `t` is the list of `a` with its first `t` letters dropped,
truncated to length `m`. -/
theorem ofFn_wordWindow {n m : ℕ} (a : Fin (n + m) → S) (t : Fin (n + 1)) :
    List.ofFn (wordWindow a t) = ((List.ofFn a).drop t).take m := by
  have := t.isLt
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro i _ _
    simp [wordWindow]

/-- If the words of `F` have length at most `m`, a word of length `n + m` has a factor in `F`
exactly when one of its windows of length `m` does. -/
theorem exists_isFactor_iff_exists_wordWindow {n m : ℕ} {F : Finset (List S)}
    (hF : ∀ u ∈ F, u.length ≤ m) (a : Fin (n + m) → S) :
    (∃ u ∈ F, IsFactor u a) ↔ ∃ t : Fin (n + 1), ∃ u ∈ F, IsFactor u (wordWindow a t) := by
  constructor
  · rintro ⟨u, hu, s, r, h⟩
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_ofFn] at hlen
    have hum := hF u hu
    refine ⟨⟨min s.length n, by omega⟩, u, hu, ?_⟩
    simp only [IsFactor, ofFn_wordWindow, ← h]
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), ← List.append_assoc,
      List.take_append, List.take_of_length_le (by simp; omega)]
    exact ⟨s.drop (min s.length n), _, rfl⟩
  · rintro ⟨t, u, hu, h⟩
    refine ⟨u, hu, h.trans ?_⟩
    rw [ofFn_wordWindow]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- A word avoids `F`: it has no factor in `F`. -/
def AvoidsFactors (F : Finset (List S)) {m : ℕ} (x : Fin m → S) : Prop :=
  ∀ u ∈ F, ¬ IsFactor u x

/-- `y` is `x` shifted by one letter: `y_i = x_{i+1}` whenever both sides are defined. -/
def IsWindowShift {m : ℕ} (x y : Fin m → S) : Prop :=
  ∀ i : Fin m, ∀ h : i.1 + 1 < m, y i = x ⟨i + 1, h⟩

/-- Along a chain of shifts, the letter `i` of the window `x_t` is the letter `i - d` of the
window `x_{t+d}`. -/
theorem apply_sub_of_isWindowShift {n m : ℕ} (x : Fin (n + 1) → Fin m → S)
    (hx : ∀ t : Fin n, IsWindowShift (x t.castSucc) (x t.succ)) (d t i : ℕ)
    (ht : t + d < n + 1) (hi : i < m) (hd : d ≤ i) :
    x ⟨t + d, ht⟩ ⟨i - d, by omega⟩ = x ⟨t, by omega⟩ ⟨i, hi⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih (by omega) (by omega)]
    have := hx ⟨t + d, by omega⟩ ⟨i - (d + 1), by omega⟩ (by change i - (d + 1) + 1 < m; omega)
    convert this using 2 <;> simp [Fin.ext_iff] <;> omega

/-- The word of length `n + m` read off a chain of `n + 1` windows of length `m`. -/
def glueWindows {n m : ℕ} (hm : 0 < m) (x : Fin (n + 1) → Fin m → S) : Fin (n + m) → S :=
  fun k => x ⟨min k.1 n, by omega⟩ ⟨k.1 - min k.1 n, by have := k.isLt; omega⟩

/-- If consecutive windows of `x` are shifts of each other, the windows of the glued word are
the windows of `x`. -/
theorem wordWindow_glueWindows {n m : ℕ} (hm : 0 < m) (x : Fin (n + 1) → Fin m → S)
    (hx : ∀ t : Fin n, IsWindowShift (x t.castSucc) (x t.succ)) (t : Fin (n + 1)) :
    wordWindow (glueWindows hm x) t = x t := by
  funext i
  have ht := t.isLt
  have hi := i.isLt
  have := apply_sub_of_isWindowShift x hx (min (t.1 + i.1) n - t) t i (by omega) hi (by omega)
  simp only [wordWindow, glueWindows]
  convert this using 2 <;> simp [Fin.ext_iff] <;> omega

/-- Gluing the windows of a word gives back the word. -/
theorem glueWindows_wordWindow {n m : ℕ} (hm : 0 < m) (a : Fin (n + m) → S) :
    glueWindows hm (fun t => wordWindow a t) = a := by
  funext k
  simp only [glueWindows, wordWindow]
  congr 1
  ext
  simp only
  omega

open Classical in
/-- If the words of `F` have length at most `m`, the words of length `n + m` avoiding `F` are in
bijection with the chains of `n + 1` shifted windows of length `m` avoiding `F`. -/
theorem numAvoidingWords_add_eq_card [Fintype S] {F : Finset (List S)} {m : ℕ}
    (hm : 0 < m) (hF : ∀ u ∈ F, u.length ≤ m) (n : ℕ) :
    numAvoidingWords S F (n + m) = #(univ.filter fun x : Fin (n + 1) →
      {x : Fin m → S // AvoidsFactors F x} =>
        ∀ t : Fin n, IsWindowShift (x t.castSucc).1 (x t.succ).1) := by
  unfold numAvoidingWords
  refine Finset.card_bij' (fun a ha t => ⟨wordWindow a t, ?_⟩)
    (fun x _ => glueWindows hm fun t => (x t).1) ?_ ?_
    (fun a _ => glueWindows_wordWindow hm a) ?_
  · intro u hu hfac
    exact (exists_isFactor_iff_exists_wordWindow hF a).not.mp
      (by push Not; exact (mem_filter.mp ha).2) ⟨t, u, hu, hfac⟩
  · intro a _
    simp only [mem_filter, mem_univ, true_and]
    intro t i h
    simp only [wordWindow, Fin.val_succ, Fin.val_castSucc]
    congr 1
    ext
    simp only
    omega
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    intro u hu hfac
    obtain ⟨t, v, hv, hvfac⟩ := (exists_isFactor_iff_exists_wordWindow hF _).mp ⟨u, hu, hfac⟩
    rw [wordWindow_glueWindows hm (fun t => (x t).1) hx] at hvfac
    exact (x t).2 v hv hvfac
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    funext t
    exact Subtype.ext (wordWindow_glueWindows hm (fun t => (x t).1) hx t)

/-- The sum of the entries of the `n`-th power of the `0/1` matrix of a relation `r` counts the
sequences `x₀, …, xₙ` with `r xₜ xₜ₊₁` for all `t`. -/
theorem sum_sum_pow_apply_eq_card {V : Type*} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (n : ℕ) :
    ∑ x, ∑ y, ((Matrix.of fun x y => if r x y then (1 : ℚ) else 0) ^ n) x y =
      #(univ.filter fun s : Fin (n + 1) → V => ∀ t : Fin n, r (s t.castSucc) (s t.succ)) := by
  simp_rw [matrix_pow_apply_eq_sum_prod, Matrix.of_apply, Finset.prod_boole, mem_univ,
    true_implies]
  rw [← Finset.sum_boole,
    ← Finset.sum_fiberwise univ (fun s : Fin (n + 1) → V => (s 0, s (Fin.last n))),
    Fintype.sum_prod_type]
  simp only [Prod.mk.injEq]

/-- The adjacency matrix of the digraph of a relation, with unit weights, is its `0/1` matrix. -/
theorem adjMatrix_ofRel_one {V : Type*} [Fintype V] (r : V → V → Prop)
    [DecidableRel r] :
    (FinDigraph.ofRel r).adjMatrix (fun _ => (1 : ℚ)) =
      Matrix.of fun x y => if r x y then 1 else 0 := by
  ext u v
  rw [FinDigraph.adjMatrix, Finset.sum_filter, Matrix.of_apply]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨(u, v), h⟩]
    · exact if_pos ⟨rfl, rfl⟩
    · rintro ⟨⟨a, b⟩, hab⟩ hne
      exact if_neg fun ⟨h₁, h₂⟩ => hne (Subtype.ext (Prod.ext h₁ h₂))
  · refine Finset.sum_eq_zero fun e _ => if_neg ?_
    rintro ⟨h1, h2⟩
    exact h (h1 ▸ h2 ▸ e.2)

/-- A series is rational once its tail `∑ₙ f(n + m) λⁿ` is: `∑ f(n) λⁿ` is a polynomial plus
`λᵐ` times the tail. -/
theorem isRationalSeries_mk_of_add {f : ℕ → ℚ} (m : ℕ)
    (h : IsRationalSeries (PowerSeries.mk fun n => f (n + m))) :
    IsRationalSeries (PowerSeries.mk f) := by
  obtain ⟨P, Q, hQ, hPQ⟩ := h
  refine ⟨PowerSeries.trunc m (PowerSeries.mk f) * Q + X ^ m * P, Q, hQ, ?_⟩
  have hsplit : PowerSeries.mk f = (PowerSeries.trunc m (PowerSeries.mk f) : PowerSeries ℚ) +
      PowerSeries.X ^ m * PowerSeries.mk fun n => f (n + m) := by
    ext n
    rw [map_add, PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    by_cases hn : n < m
    · simp [hn, show ¬ m ≤ n by omega]
    · simp [hn, show m ≤ n by omega, Nat.sub_add_cancel (not_lt.mp hn)]
  conv_lhs => rw [hsplit]
  rw [add_mul, mul_assoc, hPQ]
  simp

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {S : Type*}

/-- The window `v` of length `k` begins with a word of `F`. -/
def cycAvoidBad (F : Finset (List S)) (k : ℕ) (v : Fin k → S) : Prop :=
  ∃ u ∈ F, ∃ h : u.length ≤ k, ∀ (j : ℕ) (hj : j < u.length), u[j] = v ⟨j, by omega⟩

/-- The edges of the window digraph: `v` begins with no word of `F`, and `v'` is `v` shifted by
one letter. -/
def cycAvoidStep (F : Finset (List S)) (k : ℕ) (v v' : Fin k → S) : Prop :=
  ¬ cycAvoidBad F k v ∧ ∀ (j : ℕ) (hj : j + 1 < k), v' ⟨j, by omega⟩ = v ⟨j + 1, hj⟩

open Classical in
/-- The `0/1` adjacency matrix of the window digraph. -/
noncomputable def cycAvoidMatrix (F : Finset (List S)) (k : ℕ) :
    Matrix (Fin k → S) (Fin k → S) ℚ :=
  Matrix.of fun v v' => if cycAvoidStep F k v v' then 1 else 0

/-- The cyclic window of length `k` of the word `a` starting at position `t`. -/
def cycAvoidWindow {n : ℕ} (hn : 0 < n) (k : ℕ) (a : Fin n → S) (t : ℕ) : Fin k → S :=
  fun j => a ⟨(t + j) % n, Nat.mod_lt _ hn⟩

open Classical in
/-- `tr Bⁿ` counts the closed vertex sequences of length `n` of the window digraph. -/
theorem trace_cycAvoidMatrix_pow [Fintype S] [DecidableEq S] (F : Finset (List S)) (k n : ℕ) :
    ((cycAvoidMatrix F k) ^ n).trace =
      #(univ.filter fun x : Fin (n + 1) → Fin k → S =>
        x 0 = x (Fin.last n) ∧ ∀ t : Fin n, cycAvoidStep F k (x t.castSucc) (x t.succ)) := by
  simp only [Matrix.trace, Matrix.diag, matrix_pow_apply_eq_sum_prod, cycAvoidMatrix,
    Matrix.of_apply, prod_boole, sum_filter]
  rw [sum_comm, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x 0 = x (Fin.last n)
  · simp [← h]
  · rw [sum_eq_zero fun v _ => if_neg fun hv => h (hv.1.trans hv.2.symm), if_neg (by tauto)]
    simp

/-- In a closed sequence of windows each shifted from the previous one, the `j`-th letter of
the `t`-th window is the first letter of the window `t + j` (modulo `n`). -/
theorem apply_eq_apply_mod_of_shift {k n : ℕ} (hn : 0 < n) {x : Fin (n + 1) → Fin k → S}
    (h0 : x 0 = x (Fin.last n))
    (hs : ∀ (t : Fin n) (j : ℕ) (hj : j + 1 < k), x t.succ ⟨j, by omega⟩ = x t.castSucc ⟨j + 1, hj⟩)
    (j : ℕ) (hj : j < k) (t : Fin (n + 1)) :
    x t ⟨j, hj⟩ = x ⟨(t + j) % n, by have := Nat.mod_lt (t + j) hn; omega⟩ ⟨0, by omega⟩ := by
  induction j generalizing t with
  | zero =>
    by_cases ht : (t : ℕ) < n
    · congr 1
      ext
      simp [Nat.mod_eq_of_lt ht]
    · obtain rfl : t = Fin.last n := Fin.ext (by have := t.isLt; simp; omega)
      rw [← h0]
      congr 1
      ext
      simp
  | succ j ih =>
    have lt : ∀ t : Fin (n + 1), (ht : (t : ℕ) < n) → x t ⟨j + 1, hj⟩ =
        x ⟨(t + (j + 1)) % n, by have := Nat.mod_lt (t + (j + 1)) hn; omega⟩ ⟨0, by omega⟩ := by
      intro t ht
      have h1 := hs ⟨t, ht⟩ j hj
      rw [show (⟨t, ht⟩ : Fin n).castSucc = t from Fin.ext rfl] at h1
      rw [← h1, ih (by omega)]
      congr 2
      simp only [Fin.val_succ]
      congr 1
      omega
    by_cases ht : (t : ℕ) < n
    · exact lt t ht
    · obtain rfl : t = Fin.last n := Fin.ext (by have := t.isLt; simp; omega)
      rw [← h0, lt 0 hn]
      congr 2
      simp

open Classical in
/-- For `n ≥ 1` and `k` larger than every length in `F`, the closed vertex sequences of length
`n` of the window digraph are in bijection with the words of length `n` with no cyclic factor in
`F`: a word goes to the sequence of its cyclic windows, a sequence to the first letters of its
windows. -/
theorem card_closed_cycAvoidStep_eq_numCyclicAvoidingWords [Fintype S] [DecidableEq S]
    (F : Finset (List S)) {k n : ℕ} (hk0 : 0 < k) (hk : ∀ u ∈ F, u.length < k) (hn : 0 < n) :
    #(univ.filter fun x : Fin (n + 1) → Fin k → S =>
        x 0 = x (Fin.last n) ∧ ∀ t : Fin n, cycAvoidStep F k (x t.castSucc) (x t.succ)) =
      numCyclicAvoidingWords S F n := by
  unfold numCyclicAvoidingWords
  symm
  refine card_nbij' (fun a t => cycAvoidWindow hn k a t) (fun x t => x t.castSucc ⟨0, hk0⟩)
    ?_ ?_ ?_ ?_
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    refine ⟨?_, fun t => ⟨?_, fun j hj => ?_⟩⟩
    · funext j
      simp [cycAvoidWindow]
    · rintro ⟨u, hu, _, hbad⟩
      exact ha u hu ⟨t, fun m hm => hbad m hm⟩
    · simp only [cycAvoidWindow, Fin.val_succ, Fin.val_castSucc]
      congr 3
      omega
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rintro u hu ⟨i, hi⟩
    refine (hx.2 i).1 ⟨u, hu, (hk u hu).le, fun m hm => ?_⟩
    rw [hi m hm, apply_eq_apply_mod_of_shift hn hx.1 (fun t j hj => ((hx.2 t).2 j hj)) m (by
      have := hk u hu; omega)]
    rfl
  · intro a _
    funext t
    simp [cycAvoidWindow, Nat.mod_eq_of_lt t.isLt]
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    funext t j
    rw [apply_eq_apply_mod_of_shift hn hx.1 (fun t j hj => ((hx.2 t).2 j hj)) j j.isLt t]
    rfl

/-- `g(n) = tr Bⁿ` for `n ≥ 1`, where `B` is the adjacency matrix of the window digraph on
windows of length `k = 1 + max {ℓ(u) : u ∈ F}`. -/
theorem trace_cycAvoidMatrix_pow_eq_numCyclicAvoidingWords [Fintype S] [DecidableEq S]
    (F : Finset (List S)) {n : ℕ} (hn : 0 < n) :
    ((cycAvoidMatrix F (F.sup List.length + 1)) ^ n).trace = numCyclicAvoidingWords S F n := by
  rw [trace_cycAvoidMatrix_pow, card_closed_cycAvoidStep_eq_numCyclicAvoidingWords F
    (k := F.sup List.length + 1) (by omega) (fun u hu => Nat.lt_succ_of_le (le_sup hu)) hn]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial

/-- **Proposition 4.7.8**, first claim (p. 578): for a finite set `S` and a finite set `F` of
finite words over `S`, the generating function `∑_{n ≥ 0} f(n) λⁿ` of the number `f(n)` of words
in `Sⁿ` with no factor in `F` is rational. -/
@[enumerative_combinatorics "prop_4_7_8a"]
theorem isRationalSeries_numAvoidingWords (S : Type*) [Fintype S] (F : Finset (List S)) :
    IsRationalSeries (PowerSeries.mk fun n => (numAvoidingWords S F n : ℚ)) := by
  classical
  set m := F.sup List.length + 1
  have hm : 0 < m := by omega
  have hF : ∀ u ∈ F, u.length ≤ m := fun u hu => (Finset.le_sup hu).trans (Nat.le_succ _)
  apply isRationalSeries_mk_of_add m
  let r : {x : Fin m → S // AvoidsFactors F x} → {x : Fin m → S // AvoidsFactors F x} →
    Prop := fun x y => IsWindowShift x.1 y.1
  let D := FinDigraph.ofRel r
  let w : {p : _ × _ // r p.1 p.2} → ℚ := fun _ => 1
  have hcoef : ∀ n, (numAvoidingWords S F (n + m) : ℚ) = ∑ i, ∑ j, D.walkWeight w n i j := by
    intro n
    simp_rw [← FinDigraph.adjMatrix_pow_apply, D, w, adjMatrix_ofRel_one r,
      sum_sum_pow_apply_eq_card r, numAvoidingWords_add_eq_card hm hF]
    rfl
  refine ⟨∑ i, ∑ j, (1 - (X : ℚ[X]) • (D.adjMatrix w).map C).adjugate i j,
    (D.adjMatrix w).charpolyRev, ?_, ?_⟩
  · rw [← Matrix.reverse_charpoly, Polynomial.coeff_zero_reverse,
      (Matrix.charpoly_monic _).leadingCoeff]
    exact one_ne_zero
  · have hser : (PowerSeries.mk fun n => (numAvoidingWords S F (n + m) : ℚ)) =
        ∑ i, ∑ j, D.walkGF w i j := by
      ext n
      simp [hcoef, FinDigraph.walkGF, map_sum]
    simp_rw [hser, Finset.sum_mul, FinDigraph.walkGF_mul_charpolyRev]
    simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]

/-- **Proposition 4.7.8**, cyclic version (p. 578): for a finite set `S` and a finite set `F` of
finite words over `S`, the number `g(n)` of words in `Sⁿ` with no cyclic factor in `F` satisfies
`∑_{n ≥ 1} g(n) λⁿ = -λ Q'(λ) / Q(λ)` for some `Q ∈ ℚ[λ]` with `Q(0) = 1`. A cyclic factor may
wrap around the word more than once; with that reading ("suitably interpreted for small `n`") the
identity holds for every `n ≥ 1`. -/
@[enumerative_combinatorics "prop_4_7_8b"]
theorem exists_numCyclicAvoidingWords_mul_eq_neg_X_mul_derivative (S : Type*) [Fintype S]
    (F : Finset (List S)) :
    ∃ Q : ℚ[X], Q.coeff 0 = 1 ∧
      PowerSeries.mk (fun n => if n = 0 then 0 else (numCyclicAvoidingWords S F n : ℚ)) *
          (Q : PowerSeries ℚ) =
        ((-(X * derivative Q) : ℚ[X]) : PowerSeries ℚ) := by
  classical
  refine ⟨(cycAvoidMatrix F (F.sup List.length + 1)).charpolyRev, ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
  · rw [← mk_trace_pow_mul_charpolyRev]
    congr 2
    funext n
    split_ifs with hn
    · rfl
    · rw [trace_cycAvoidMatrix_pow_eq_numCyclicAvoidingWords F (Nat.pos_of_ne_zero hn)]

/-- The first values of `g(n)` in Example 4.7.6 (p. 578), letters `0, 1, 2` for the book's
`1, 2, 3`: `g(1) = 2` and `g(2) = 6` words over `[3]` have no cyclic factor `11` or `23`, as
`(4.38)` gives. -/
@[enumerative_combinatorics "lem_4_7_p578_cyclic_avoid_small"]
theorem numCyclicAvoidingWords_fin_three_one_two :
    numCyclicAvoidingWords (Fin 3) {[0, 0], [1, 2]} 1 = 2 ∧
      numCyclicAvoidingWords (Fin 3) {[0, 0], [1, 2]} 2 = 6 := by
  unfold numCyclicAvoidingWords IsCyclicFactor
  constructor <;> rw [filter_congr_decidable] <;> decide

end EnumerativeCombinatorics
