/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Digraph.TransferMatrix
public import EnumerativeCombinatorics.Digraph.Walk

/-!
# Permutations with bounded offsets

## Permutations with bounded offsets via the transfer-matrix method

The counting steps of Proposition 4.7.10(a) of Stanley, *Enumerative Combinatorics* Vol. 1.
Fix `S ⊆ [-m, m]` with `m ≥ 1` and put `L = p + 1 = 2m`. A permutation `w ∈ 𝔖ₙ` with every
`w_i - i ∈ S` is read as its offset word `α_i = w_i - i`; for `n = M + L` with `M ≥ 1`, the
offset words are in bijection with the sequences `x⁰, …, x^M` of words of length `L` over `S`
(the windows `x^t = α_t ⋯ α_{t+L-1}`) with `x⁰` in an initial set, `x^M` in a terminal set, and
consecutive windows overlapping and admissible. Counting these sequences by the entries of a
power of the `0/1` matrix of the window relation, and Theorem 4.7.2, give rationality.

Letters of words are read as integers through `bandPermGet`, which is `0` past the end of the
word, so that the index arithmetic happens in `ℕ`.

## Cyclic band permutations as closed walks (proof of Proposition 4.7.10(b))

For a finite set `S ⊆ ℤ` whose elements differ by at most `K`, and `n > K`, the permutations
`w ∈ 𝔖ₙ` with every `w_i - i` congruent modulo `n` to an element of `S` correspond to the words
`α ∈ Sⁿ` for which the residues of `i + α_i` are pairwise distinct; these are the words all of
whose cyclic windows `α_p ⋯ α_{p+K}` are admissible (the integers `t + α_{p+t}` are distinct);
and these correspond to the closed walks of length `n` in the offset-window digraph on `S^K`.

## Simple applications: permutations with bounded offsets (Section 4.7.3)

Proposition 4.7.10: the number `f_S(n)` of permutations `w ∈ 𝔖ₙ` with `w_i - i ∈ S` has a rational
generating function, and the number `g_S(n)` of those with `w_i - i ≡ j (mod n)` for some `j ∈ S`
agrees for all large `n` with the coefficients of some `-λ Q'(λ) / Q(λ)`. The small values
`g_S(1) = 1`, `g_S(2) = 2` for `S = {-1, 0, 1}`, which differ from the values `3` and `5` given by
`(4.40)` (Example 4.7.9).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

section BandPerm

variable {S : Finset ℤ}

/-- The `i`-th letter of a word over `S`, read as an integer, and `0` past the end of the word. -/
def bandPermGet {k : ℕ} (x : Fin k → S) (i : ℕ) : ℤ :=
  if h : i < k then (x ⟨i, h⟩ : ℤ) else 0

/-- Within the word, `bandPermGet x i` is the `i`-th letter of `x`. -/
theorem bandPermGet_of_lt {k : ℕ} (x : Fin k → S) {i : ℕ} (h : i < k) :
    bandPermGet x i = x ⟨i, h⟩ :=
  dif_pos h

/-- At a position `i : Fin k`, `bandPermGet x i` is the letter `x i`. -/
theorem bandPermGet_fin {k : ℕ} (x : Fin k → S) (i : Fin k) : bandPermGet x i = x i :=
  bandPermGet_of_lt x i.2

/-- Two words of length `k` over `S` are equal if their letters agree as integers at every
position `i < k`. -/
theorem eq_of_bandPermGet_eq {k : ℕ} {x y : Fin k → S}
    (h : ∀ i < k, bandPermGet x i = bandPermGet y i) : x = y := by
  funext i
  apply Subtype.ext
  simpa [bandPermGet_fin] using h i i.2

/-- If `S ⊆ [-m, m]`, then every value of `bandPermGet x` lies in `[-m, m]`. -/
theorem bandPermGet_bound {m : ℕ} (hm : ∀ s ∈ S, -(m : ℤ) ≤ s ∧ s ≤ m) {k : ℕ}
    (x : Fin k → S) (i : ℕ) : -(m : ℤ) ≤ bandPermGet x i ∧ bandPermGet x i ≤ m := by
  unfold bandPermGet
  split_ifs with h
  · exact hm _ (x ⟨i, h⟩).2
  · omega

/-- The edge relation of the offset-window digraph, on integer sequences: `g` is `f` shifted by
one place (on the first `p` letters of `g`), and the window `f 0, g 0, …, g p` is admissible, i.e.
the integers `k + z_k` over its positions `k ≤ p + 1` are distinct. -/
def BandPermStep (p : ℕ) (f g : ℕ → ℤ) : Prop :=
  (∀ s < p, f (s + 1) = g s) ∧
    ∀ a ≤ p + 1, ∀ b ≤ p + 1,
      (a : ℤ) + (if a = 0 then f 0 else g (a - 1)) = b + (if b = 0 then f 0 else g (b - 1)) →
        a = b

variable (S) in
/-- The offset words of the permutations counted by `numBandPerms S n`: words `α` over `S` of
length `n` with every `i + α_i` in `[0, n)` and `i ↦ i + α_i` injective. -/
noncomputable def bandPermWords (n : ℕ) : Finset (Fin n → S) := by
  classical exact univ.filter fun α =>
    (∀ i < n, 0 ≤ (i : ℤ) + bandPermGet α i ∧ (i : ℤ) + bandPermGet α i < n) ∧
      ∀ i < n, ∀ j < n, (i : ℤ) + bandPermGet α i = j + bandPermGet α j → i = j

variable (S) in
/-- The initial windows: `s + x_s ≥ 0` for every position `s`. -/
noncomputable def bandPermInit (p : ℕ) : Finset (Fin (p + 1) → S) := by
  classical exact univ.filter fun x => ∀ s ≤ p, 0 ≤ (s : ℤ) + bandPermGet x s

variable (S) in
/-- The terminal windows: `s + y_s ≤ p` for every position `s`. -/
noncomputable def bandPermTerm (p : ℕ) : Finset (Fin (p + 1) → S) := by
  classical exact univ.filter fun y => ∀ s ≤ p, (s : ℤ) + bandPermGet y s ≤ p

variable (S) in
/-- The vertex sequences of length `M` of the offset-window digraph from an initial window to a
terminal window. -/
noncomputable def bandPermSeqs (p M : ℕ) : Finset (Fin (M + 1) → Fin (p + 1) → S) := by
  classical exact univ.filter (fun q =>
    q 0 ∈ bandPermInit S p ∧ q (Fin.last M) ∈ bandPermTerm S p ∧
      ∀ t : Fin M, BandPermStep p (bandPermGet (q t.castSucc)) (bandPermGet (q t.succ)))

variable (S) in
/-- The `0/1` matrix of the offset-window relation. -/
noncomputable def bandPermMatrix (p : ℕ) : Matrix (Fin (p + 1) → S) (Fin (p + 1) → S) ℚ := by
  classical exact
    Matrix.of fun x y => if BandPermStep p (bandPermGet x) (bandPermGet y) then 1 else 0

/-! ### Permutations and offset words -/

/-- The number `numBandPerms S n` of permutations `w ∈ 𝔖ₙ` with every `w_i - i ∈ S` equals the
number of offset words `bandPermWords S n`, via `w ↦ (w_i - i)_i`. -/
theorem numBandPerms_eq_card_bandPermWords (S : Finset ℤ) (n : ℕ) :
    numBandPerms S n = #(bandPermWords S n) := by
  classical
  unfold numBandPerms
  refine Finset.card_bij (fun w hw => fun i => ⟨(w i : ℤ) - i, (mem_filter.1 hw).2 i⟩)
    ?_ ?_ ?_
  · intro w _
    simp only [bandPermWords, mem_filter, mem_univ, true_and]
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rw [bandPermGet_of_lt _ hi]
      have := (w ⟨i, hi⟩).2
      simp only
      omega
    · rw [bandPermGet_of_lt _ hi, bandPermGet_of_lt _ hj] at hij
      simp only at hij
      have h1 : (w ⟨i, hi⟩ : ℕ) = w ⟨j, hj⟩ := by omega
      simpa using w.injective (Fin.ext h1)
  · intro w _ w' _ h
    ext i
    have := congrFun h i
    simp only [Subtype.mk.injEq] at this
    omega
  · intro α hα
    simp only [bandPermWords, mem_filter, mem_univ, true_and] at hα
    obtain ⟨hb, hinj⟩ := hα
    have hb' : ∀ i : Fin n, 0 ≤ (i : ℤ) + α i ∧ (i : ℤ) + α i < n := fun i => by
      simpa [bandPermGet_fin] using hb i i.2
    let f : Fin n → Fin n := fun i => ⟨((i : ℤ) + α i).toNat, by have := hb' i; omega⟩
    have hf : Function.Injective f := by
      intro i j hij
      simp only [f, Fin.mk.injEq] at hij
      have := hinj i i.2 j j.2
      simp only [bandPermGet_fin] at this
      have h1 := hb' i
      have h2 := hb' j
      exact Fin.ext (this (by omega))
    have hfb := Finite.injective_iff_bijective.1 hf
    have hw : ∀ i, ((Equiv.ofBijective f hfb i : ℕ) : ℤ) = i + α i := fun i => by
      have := hb' i
      simp only [Equiv.ofBijective_apply, f]
      omega
    refine ⟨Equiv.ofBijective f hfb, mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, ?_⟩
    · rw [hw]
      simp
    · funext i
      apply Subtype.ext
      simp only
      rw [hw]
      ring

/-! ### Offset words and window sequences -/

/-- The overlapping windows `x^t = α_t ⋯ α_{t+p}` of a word `α`. -/
def bandPermToSeq {M p : ℕ} (α : Fin (M + p + 1) → S) : Fin (M + 1) → Fin (p + 1) → S :=
  fun t s => α ⟨t + s, by omega⟩

/-- The `s`-th letter of the window `x^t = α_t ⋯ α_{t+p}` is the letter `α_{t+s}`. -/
theorem bandPermGet_toSeq {M p : ℕ} (α : Fin (M + p + 1) → S) (t : Fin (M + 1)) {s : ℕ}
    (hs : s < p + 1) : bandPermGet (bandPermToSeq α t) s = bandPermGet α (t + s) := by
  rw [bandPermGet_of_lt _ hs, bandPermGet_of_lt _ (by omega)]
  rfl

/-- The word read off a window sequence: the first letters of `x⁰, …, x^{M-1}`, then `x^M`. -/
def bandPermOfSeq {M p : ℕ} (q : Fin (M + 1) → Fin (p + 1) → S) : Fin (M + p + 1) → S :=
  fun i => if h : (i : ℕ) < M then q ⟨i, by omega⟩ ⟨0, by omega⟩
    else q (Fin.last M) ⟨i - M, by omega⟩

/-- The `s`-th letter of the `t`-th window, as an integer (`0` out of range). -/
def bandPermGet2 {M p : ℕ} (q : Fin (M + 1) → Fin (p + 1) → S) (t : ℕ) : ℕ → ℤ :=
  if h : t < M + 1 then bandPermGet (q ⟨t, h⟩) else fun _ => 0

/-- For `t ≤ M`, `bandPermGet2 q t` reads the letters of the window `q t`. -/
theorem bandPermGet2_of_lt {M p : ℕ} (q : Fin (M + 1) → Fin (p + 1) → S) {t : ℕ}
    (h : t < M + 1) : bandPermGet2 q t = bandPermGet (q ⟨t, h⟩) :=
  dif_pos h

/-- The `i`-th letter of `bandPermOfSeq q` is the first letter of the window `q i` for `i < M`,
and the `(i - M)`-th letter of the window `q M` otherwise. -/
theorem bandPermGet_ofSeq {M p : ℕ} (q : Fin (M + 1) → Fin (p + 1) → S) {i : ℕ}
    (hi : i < M + p + 1) : bandPermGet (bandPermOfSeq q) i =
      if i < M then bandPermGet2 q i 0 else bandPermGet2 q M (i - M) := by
  rw [bandPermGet_of_lt _ hi]
  by_cases h : i < M
  · rw [if_pos h, bandPermGet2_of_lt q (by omega), bandPermGet_of_lt _ (by omega)]
    simp [bandPermOfSeq, h]
  · rw [if_neg h, bandPermGet2_of_lt q (by omega), bandPermGet_of_lt _ (by omega)]
    simp [bandPermOfSeq, h, Fin.last]

/-- If consecutive windows of `q` overlap, i.e. the `(s + 1)`-th letter of `q t` is the `s`-th
letter of `q (t + 1)`, then the `s`-th letter of each window `q t` is the `(t + s)`-th letter of
`bandPermOfSeq q`. -/
theorem bandPermGet_ofSeq_add_of_overlap {M p : ℕ} (q : Fin (M + 1) → Fin (p + 1) → S)
    (hov : ∀ t < M, ∀ s < p, bandPermGet2 q t (s + 1) = bandPermGet2 q (t + 1) s) :
    ∀ s ≤ p, ∀ t ≤ M, bandPermGet (bandPermOfSeq q) (t + s) = bandPermGet2 q t s := by
  intro s
  induction s with
  | zero =>
    intro _ t ht
    rw [bandPermGet_ofSeq q (by omega)]
    by_cases h : t + 0 < M
    · rw [if_pos h, Nat.add_zero]
    · rw [if_neg h]
      have : t = M := by omega
      subst this
      simp
  | succ s ih =>
    intro hs t ht
    rcases Nat.lt_or_ge t M with h | h
    · rw [hov t h s (by omega), ← ih (by omega) (t + 1) (by omega)]
      congr 1
      omega
    · have : t = M := by omega
      subst this
      rw [bandPermGet_ofSeq q (by omega), if_neg (by omega)]
      congr 1
      omega

/-- Consecutive windows of a sequence in `bandPermSeqs S p M` are related by `BandPermStep p`. -/
theorem bandPermStep_of_mem_bandPermSeqs {M p : ℕ} {q : Fin (M + 1) → Fin (p + 1) → S}
    (hq : q ∈ bandPermSeqs S p M) {t : ℕ} (ht : t < M) :
    BandPermStep p (bandPermGet2 q t) (bandPermGet2 q (t + 1)) := by
  simp only [bandPermSeqs, mem_filter, mem_univ, true_and] at hq
  rw [bandPermGet2_of_lt q (by omega), bandPermGet2_of_lt q (by omega)]
  exact hq.2.2 ⟨t, ht⟩

/-- For `q ∈ bandPermSeqs S p M`, the `s`-th letter of each window `q t` is the `(t + s)`-th
letter of `bandPermOfSeq q`. -/
theorem bandPermGet_ofSeq_add_of_mem {M p : ℕ} {q : Fin (M + 1) → Fin (p + 1) → S}
    (hq : q ∈ bandPermSeqs S p M) :
    ∀ s ≤ p, ∀ t ≤ M, bandPermGet (bandPermOfSeq q) (t + s) = bandPermGet2 q t s :=
  bandPermGet_ofSeq_add_of_overlap q fun _ ht s hs =>
    (bandPermStep_of_mem_bandPermSeqs hq ht).1 s hs

/-- The windows of an offset word form a window sequence. -/
theorem bandPermToSeq_mem_bandPermSeqs {M p : ℕ} {α : Fin (M + p + 1) → S}
    (hα : α ∈ bandPermWords S (M + p + 1)) : bandPermToSeq α ∈ bandPermSeqs S p M := by
  classical
  simp only [bandPermWords, mem_filter, mem_univ, true_and] at hα
  obtain ⟨hb, hinj⟩ := hα
  simp only [bandPermSeqs, bandPermInit, bandPermTerm, mem_filter, mem_univ, true_and]
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun t => ⟨fun s hs => ?_, fun a ha b hb' hab => ?_⟩⟩
  · rw [bandPermGet_toSeq _ _ (by omega)]
    simpa using (hb s (by omega)).1
  · rw [bandPermGet_toSeq _ _ (by omega)]
    have := (hb (M + s) (by omega)).2
    simp only [Fin.val_last]
    push_cast at this
    omega
  · rw [bandPermGet_toSeq _ _ (by omega), bandPermGet_toSeq _ _ (by omega)]
    simp only [Fin.val_castSucc, Fin.val_succ]
    congr 1
    omega
  · have hw : ∀ k ≤ p + 1, (if k = 0 then bandPermGet (bandPermToSeq α t.castSucc) 0
        else bandPermGet (bandPermToSeq α t.succ) (k - 1)) = bandPermGet α (t + k) := by
      intro k hk
      split_ifs with hk0
      · subst hk0
        rw [bandPermGet_toSeq _ _ (by omega)]
        simp
      · rw [bandPermGet_toSeq _ _ (by omega)]
        simp only [Fin.val_succ]
        congr 1
        omega
    rw [hw a ha, hw b hb'] at hab
    have := hinj (t + a) (by omega) (t + b) (by omega) (by push_cast; omega)
    omega

/-- If `S ⊆ [-m, m]`, `p + 1 = 2m` and `M ≥ 1`, then the word read off a window sequence is an
offset word. -/
theorem bandPermOfSeq_mem_bandPermWords {m p M : ℕ} (hp : p + 1 = 2 * m)
    (hm : ∀ s ∈ S, -(m : ℤ) ≤ s ∧ s ≤ m) (hM : 1 ≤ M) {q : Fin (M + 1) → Fin (p + 1) → S}
    (hq : q ∈ bandPermSeqs S p M) : bandPermOfSeq q ∈ bandPermWords S (M + p + 1) := by
  classical
  have hpz : (p : ℤ) + 1 = 2 * m := mod_cast hp
  have hc := bandPermGet_ofSeq_add_of_mem hq
  have hR := fun t (ht : t < M) => bandPermStep_of_mem_bandPermSeqs hq ht
  simp only [bandPermSeqs, bandPermInit, bandPermTerm, mem_filter, mem_univ, true_and] at hq
  obtain ⟨hI, hT, -⟩ := hq
  have hab := bandPermGet_bound hm (bandPermOfSeq q)
  simp only [bandPermWords, mem_filter, mem_univ, true_and]
  have key : ∀ i j, i < j → j < M + p + 1 →
      (i : ℤ) + bandPermGet (bandPermOfSeq q) i ≠ j + bandPermGet (bandPermOfSeq q) j := by
    intro i j hij hj heq
    have hji : j ≤ i + p + 1 := by
      have := hab i
      have := hab j
      omega
    have hw : ∀ k ≤ p + 1, (if k = 0 then bandPermGet2 q (min i (M - 1)) 0
        else bandPermGet2 q (min i (M - 1) + 1) (k - 1)) =
          bandPermGet (bandPermOfSeq q) (min i (M - 1) + k) := by
      intro k hk
      split_ifs with hk0
      · subst hk0
        rw [← hc 0 (by omega) _ (by omega)]
      · rw [← hc (k - 1) (by omega) _ (by omega)]
        congr 1
        omega
    have h1 := (hR (min i (M - 1)) (by omega)).2 (i - min i (M - 1)) (by omega)
      (j - min i (M - 1)) (by omega)
    rw [hw _ (by omega), hw _ (by omega), show min i (M - 1) + (i - min i (M - 1)) = i by omega,
      show min i (M - 1) + (j - min i (M - 1)) = j by omega] at h1
    have := h1 (by omega)
    omega
  refine ⟨fun i hi => ⟨?_, ?_⟩, fun i hi j hj hij => ?_⟩
  · by_cases h : i ≤ p
    · rw [← zero_add i, hc i h 0 (by omega),
        show bandPermGet2 q 0 = bandPermGet (q 0) from bandPermGet2_of_lt q _]
      simpa using hI i h
    · have := hab i
      omega
  · by_cases h : M ≤ i
    · have := hT (i - M) (by omega)
      have e : i = M + (i - M) := by omega
      rw [e, hc (i - M) (by omega) M le_rfl,
        show bandPermGet2 q M = bandPermGet (q (Fin.last M)) from bandPermGet2_of_lt q _]
      push_cast
      omega
    · have := hab i
      omega
  · rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j h hj)
    · exact h
    · exact absurd hij.symm (key j i h hi)

/-- If `S ⊆ [-m, m]`, `p + 1 = 2m` and `M ≥ 1`, then the offset words `bandPermWords S (M + p + 1)`
are as many as the window sequences `bandPermSeqs S p M`. -/
theorem card_bandPermWords_eq_card_bandPermSeqs {m p M : ℕ} (hp : p + 1 = 2 * m)
    (hm : ∀ s ∈ S, -(m : ℤ) ≤ s ∧ s ≤ m) (hM : 1 ≤ M) :
    #(bandPermWords S (M + p + 1)) = #(bandPermSeqs S p M) := by
  refine Finset.card_bij' (fun α _ => bandPermToSeq α) (fun q _ => bandPermOfSeq q)
    (fun _ hα => bandPermToSeq_mem_bandPermSeqs hα)
    (fun _ hq => bandPermOfSeq_mem_bandPermWords hp hm hM hq) ?_ ?_
  · intro α _
    apply eq_of_bandPermGet_eq
    intro i hi
    rw [bandPermGet_ofSeq _ hi]
    split_ifs with h
    · rw [bandPermGet2_of_lt _ (by omega), bandPermGet_toSeq _ _ (by omega)]
      simp
    · rw [bandPermGet2_of_lt _ (by omega), bandPermGet_toSeq _ _ (by omega)]
      congr 1
      change M + (i - M) = i
      omega
  · intro q hq
    have hc := bandPermGet_ofSeq_add_of_mem hq
    funext t
    apply eq_of_bandPermGet_eq
    intro s hs
    rw [bandPermGet_toSeq _ _ hs, hc s (by omega) t (by omega), bandPermGet2_of_lt q t.2]

/-! ### Window sequences and powers of the window matrix -/

/-- The number of window sequences `bandPermSeqs S p M` is the sum, over initial windows `x` and
terminal windows `y`, of the `(x, y)` entry of the `M`-th power of `bandPermMatrix S p`. -/
theorem card_bandPermSeqs_eq_sum (S : Finset ℤ) (p M : ℕ) :
    (#(bandPermSeqs S p M) : ℚ) =
      ∑ x ∈ bandPermInit S p, ∑ y ∈ bandPermTerm S p, (bandPermMatrix S p ^ M) x y := by
  classical
  simp_rw [matrix_pow_apply_eq_sum_prod]
  simp only [bandPermMatrix, Matrix.of_apply, Finset.prod_boole]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  simp only [bandPermSeqs, Finset.sum_filter]
  conv_rhs => enter [2, x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    mem_univ, true_imp_iff]

/-! ### Rationality -/

/-- If `∑ g(M) x^M` times a polynomial `Q` with `Q(0) ≠ 0` is a polynomial, and `c (M + K) = g M`
for all `M ≥ N`, then `∑ c(n) x^n` is a rational power series. -/
theorem isRationalSeries_mk_of_eventually_eq {c g : ℕ → ℚ} {P Q : ℚ[X]} (hQ : Q.coeff 0 ≠ 0)
    (hg : PowerSeries.mk g * (Q : PowerSeries ℚ) = P) (K N : ℕ)
    (hc : ∀ M ≥ N, c (M + K) = g M) : IsRationalSeries (PowerSeries.mk c) := by
  set d : ℕ → ℚ := fun n => c n - if K ≤ n then g (n - K) else 0
  have hd : PowerSeries.mk d =
      ((PowerSeries.trunc (N + K) (PowerSeries.mk d) : ℚ[X]) : PowerSeries ℚ) := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h
    · rfl
    · simp only [PowerSeries.coeff_mk, d]
      rw [if_pos (by omega)]
      have := hc (n - K) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      rw [this, sub_self]
  have hc' : PowerSeries.mk c = PowerSeries.mk d + PowerSeries.X ^ K * PowerSeries.mk g := by
    ext n
    simp [d, PowerSeries.coeff_X_pow_mul']
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℚ[X], (D0 : PowerSeries ℚ) = PowerSeries.mk d := ⟨_, hd.symm⟩
  refine ⟨D0 * Q + X ^ K * P, Q, hQ, ?_⟩
  rw [hc', add_mul, ← hD0, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_X, ← hg]
  ring

/-- For a square matrix `B` and sets `I`, `T` of indices, the power series
`∑_M (∑_{x ∈ I, y ∈ T} (B ^ M) x y) X^M` times the reversed characteristic polynomial of `B` is
the polynomial `∑_{x ∈ I, y ∈ T} adj(1 - X B) x y`. -/
theorem mk_sum_pow_apply_mul_charpolyRev {V : Type*} [Fintype V] [DecidableEq V] (B : Matrix V V ℚ)
    (I T : Finset V) :
    PowerSeries.mk (fun M => ∑ x ∈ I, ∑ y ∈ T, (B ^ M) x y) * (B.charpolyRev : PowerSeries ℚ) =
      ((∑ x ∈ I, ∑ y ∈ T, (1 - (X : ℚ[X]) • B.map C).adjugate x y : ℚ[X]) :
        PowerSeries ℚ) := by
  classical
  let D := FinDigraph.ofRel (fun _ _ : V => True)
  let w : {p : V × V // True} → ℚ := fun e => B e.1.1 e.1.2
  have hA : D.adjMatrix w = B := by
    ext u v
    simp only [FinDigraph.adjMatrix]
    rw [Finset.sum_eq_single_of_mem ⟨(u, v), trivial⟩]
    · simp [D, FinDigraph.ofRel]
    · rintro ⟨⟨a, b⟩, _⟩ he hne
      simp only [D, FinDigraph.ofRel, mem_filter, mem_univ, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact absurd rfl hne
  have key := fun x y => D.walkGF_mul_charpolyRev w x y
  simp only [hA] at key
  have hW : ∀ x y, D.walkGF w x y = PowerSeries.mk fun n => (B ^ n) x y := by
    intro x y
    ext n
    simp [FinDigraph.walkGF, ← D.adjMatrix_pow_apply, hA]
  have hG : PowerSeries.mk (fun M => ∑ x ∈ I, ∑ y ∈ T, (B ^ M) x y) =
      ∑ x ∈ I, ∑ y ∈ T, D.walkGF w x y := by
    ext n
    simp [hW, map_sum]
  have hsum : ∀ (s : Finset V) (f : V → ℚ[X]),
      ((∑ i ∈ s, f i : ℚ[X]) : PowerSeries ℚ) = ∑ i ∈ s, (f i : PowerSeries ℚ) := fun s f =>
    map_sum Polynomial.coeToPowerSeries.ringHom f s
  rw [hG, hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => key x y

end BandPerm

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- The residue of an integer modulo `n`, as an element of `Fin n`. -/
def finResidue {n : ℕ} [NeZero n] (x : ℤ) : Fin n :=
  ⟨(x % n).toNat, by
    have h0 := Int.emod_nonneg x (by have := NeZero.pos n; omega : (n : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos x (by have := NeZero.pos n; omega : (0 : ℤ) < n)
    omega⟩

/-- The residue `finResidue x`, viewed as an integer, is `x % n`. -/
theorem finResidue_val {n : ℕ} [NeZero n] (x : ℤ) : ((finResidue x : Fin n) : ℤ) = x % n := by
  have h0 := Int.emod_nonneg x (by have := NeZero.pos n; omega : (n : ℤ) ≠ 0)
  simp only [finResidue]
  omega

/-- Two integers have the same residue modulo `n` if and only if they are congruent modulo `n`. -/
theorem finResidue_eq_iff {n : ℕ} [NeZero n] {x y : ℤ} :
    (finResidue x : Fin n) = finResidue y ↔ x ≡ y [ZMOD n] := by
  rw [Fin.ext_iff, ← Int.natCast_inj, Int.ModEq]
  push_cast [finResidue_val]
  rfl

/-- The residue `finResidue x`, viewed as an integer, is congruent to `x` modulo `n`. -/
theorem finResidue_modEq {n : ℕ} [NeZero n] (x : ℤ) :
    ((finResidue x : Fin n) : ℤ) ≡ x [ZMOD n] := by
  rw [finResidue_val]
  exact Int.mod_modEq x n

/-- The residue of the integer underlying `i : Fin n` is `i`. -/
theorem finResidue_natCast {n : ℕ} [NeZero n] (i : Fin n) : finResidue (i : ℤ) = i := by
  ext
  have := i.isLt
  simp only [finResidue]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- Two integers congruent modulo `n` whose difference has absolute value less than `n` are equal.
-/
theorem eq_of_modEq_of_abs_sub_lt {n : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD n]) (hxy : |x - y| < n) :
    x = y := by
  have := Int.eq_zero_of_abs_lt_dvd h.symm.dvd hxy
  omega

/-- For `n > K`, where the elements of `S` differ by at most `K`, the permutations counted by
`g_S(n)` correspond to the words `α ∈ Sⁿ` for which the residues of `i + α_i` are distinct. -/
theorem numCyclicBandPerms_eq_card_injective {S : Finset ℤ} {K n : ℕ} [NeZero n]
    (hS : ∀ s ∈ S, ∀ s' ∈ S, |s - s'| ≤ K) (hn : K < n) :
    numCyclicBandPerms S n = #(univ.filter fun α : Fin n → S =>
      Function.Injective fun i : Fin n => (finResidue ((i : ℤ) + α i) : Fin n)) := by
  classical
  unfold numCyclicBandPerms
  symm
  refine card_bij (fun α hα => Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (mem_filter.mp hα).2)) ?_ ?_ ?_
  · intro α _
    simp only [mem_filter, mem_univ, true_and, Equiv.ofBijective_apply]
    intro i
    refine ⟨α i, (α i).2, ?_⟩
    simpa using (finResidue_modEq (n := n) ((i : ℤ) + α i)).sub_right (i : ℤ)
  · intro α _ β _ h
    funext i
    have h1 := congrArg (fun w : Equiv.Perm (Fin n) => w i) h
    simp only [Equiv.ofBijective_apply, finResidue_eq_iff] at h1
    have h2 := Int.ModEq.add_left_cancel' (i : ℤ) h1
    exact Subtype.ext (eq_of_modEq_of_abs_sub_lt h2 (by have := hS _ (α i).2 _ (β i).2; omega))
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    choose f hfS hf using hw
    have key : ∀ i : Fin n, finResidue ((i : ℤ) + f i) = w i := by
      intro i
      rw [← finResidue_natCast (w i), finResidue_eq_iff]
      simpa using (hf i).symm.add_left (i : ℤ)
    refine ⟨fun i => ⟨f i, hfS i⟩, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      intro i j hij
      simp only [key] at hij
      exact w.injective hij
    · ext i
      simp [key]

/-- If the residues of `i + α_i` are distinct, then every cyclic window `α_p ⋯ α_{p+K}` with
`K < n` is admissible. -/
theorem injective_window_of_injective_finResidue {S : Finset ℤ} {K n : ℕ} [NeZero n] (hn : K < n)
    {α : Fin n → S}
    (h : Function.Injective fun i : Fin n => (finResidue ((i : ℤ) + α i) : Fin n)) (p : Fin n) :
    Function.Injective fun t : Fin (K + 1) => (t : ℤ) + α (finResidue ((p : ℤ) + t)) := by
  intro t t' htt
  simp only at htt
  have h1 : finResidue ((p : ℤ) + t) = (finResidue ((p : ℤ) + t') : Fin n) := by
    apply h
    simp only [finResidue_eq_iff]
    have e1 := (finResidue_modEq (n := n) ((p : ℤ) + t)).add_right
      (α (finResidue ((p : ℤ) + t)) : ℤ)
    have e2 := (finResidue_modEq (n := n) ((p : ℤ) + t')).add_right
      (α (finResidue ((p : ℤ) + t')) : ℤ)
    refine e1.trans ?_
    rw [show (p : ℤ) + t + α (finResidue ((p : ℤ) + t)) =
      (p : ℤ) + t' + α (finResidue ((p : ℤ) + t')) by linarith]
    exact e2.symm
  rw [finResidue_eq_iff] at h1
  have h2 := Int.ModEq.add_left_cancel' (p : ℤ) h1
  have := eq_of_modEq_of_abs_sub_lt h2 (by
    have := t.isLt
    have := t'.isLt
    rw [abs_lt]
    omega)
  exact Fin.ext (by exact_mod_cast this)

/-- If every cyclic window of `α` of length `K + 1` is admissible, then integers `u ≤ v ≤ u + K`
with `u + α_u = v + α_v` (indices modulo `n`) are equal. -/
theorem eq_of_injective_window {S : Finset ℤ} {K n : ℕ} [NeZero n] {α : Fin n → S}
    (hW : ∀ p : Fin n, Function.Injective fun t : Fin (K + 1) =>
      (t : ℤ) + α (finResidue ((p : ℤ) + t)))
    {u v : ℤ} (huv : u ≤ v) (hvu : v - u ≤ K)
    (he : u + α (finResidue u) = v + α (finResidue v)) : u = v := by
  have hres : ∀ x y : ℤ, x ≡ y [ZMOD n] → α (finResidue x) = α (finResidue y) :=
    fun x y h => by rw [finResidue_eq_iff.mpr h]
  have e0 : α (finResidue ((finResidue u : Fin n) + ((0 : Fin (K + 1)) : ℤ))) =
      α (finResidue u) := hres _ _ (by simpa using finResidue_modEq u)
  have e1 : α (finResidue ((finResidue u : Fin n) +
      (((⟨(v - u).toNat, by omega⟩ : Fin (K + 1)) : ℕ) : ℤ))) = α (finResidue v) := by
    apply hres
    have := (finResidue_modEq (n := n) u).add_right ((v - u).toNat : ℤ)
    refine this.trans ?_
    rw [Int.toNat_of_nonneg (by omega)]
    ring_nf
    rfl
  have key := @hW (finResidue u) 0 ⟨(v - u).toNat, by omega⟩ (by
    simp only
    rw [e0, e1]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add]
    rw [Int.toNat_of_nonneg (by omega)]
    linarith)
  have := congrArg Fin.val key
  simp only [Fin.val_zero] at this
  omega

/-- If the elements of `S` differ by at most `K` and every cyclic window of `α` of length `K + 1`
is admissible, then the residues of `i + α_i` are distinct. -/
theorem injective_finResidue_of_injective_window {S : Finset ℤ} {K n : ℕ} [NeZero n]
    (hS : ∀ s ∈ S, ∀ s' ∈ S, |s - s'| ≤ K) {α : Fin n → S}
    (hW : ∀ p : Fin n, Function.Injective fun t : Fin (K + 1) =>
      (t : ℤ) + α (finResidue ((p : ℤ) + t))) :
    Function.Injective fun i : Fin n => (finResidue ((i : ℤ) + α i) : Fin n) := by
  have hres : ∀ x y : ℤ, x ≡ y [ZMOD n] → α (finResidue x) = α (finResidue y) :=
    fun x y h => by rw [finResidue_eq_iff.mpr h]
  intro i j hij
  simp only [finResidue_eq_iff] at hij
  obtain ⟨q, hq⟩ := hij.dvd
  have hj' : α (finResidue ((j : ℤ) - n * q)) = α j := by
    rw [hres _ (j : ℤ) (by
      rw [Int.modEq_iff_dvd]
      exact ⟨q, by ring⟩), finResidue_natCast]
  have hi' : α (finResidue (i : ℤ)) = α i := by rw [finResidue_natCast]
  have hbd := hS _ (α i).2 _ (α j).2
  rw [abs_le] at hbd
  have heq : (i : ℤ) = j - n * q := by
    rcases le_total (i : ℤ) (j - n * q) with h | h
    · exact eq_of_injective_window hW h (by linarith) (by rw [hj', hi']; linarith)
    · exact (eq_of_injective_window hW h (by linarith) (by rw [hj', hi']; linarith)).symm
  rw [← finResidue_natCast i, ← finResidue_natCast j, finResidue_eq_iff,
    Int.modEq_iff_dvd]
  exact ⟨q, by rw [heq]; ring⟩

/-- For `n > K`, where the elements of `S` differ by at most `K`, the residues of `i + α_i` are
distinct if and only if every cyclic window `α_p ⋯ α_{p+K}` is admissible: the integers
`t + α_{p+t}` (`0 ≤ t ≤ K`) are distinct. -/
theorem injective_finResidue_iff {S : Finset ℤ} {K n : ℕ} [NeZero n]
    (hS : ∀ s ∈ S, ∀ s' ∈ S, |s - s'| ≤ K) (hn : K < n) (α : Fin n → S) :
    (Function.Injective fun i : Fin n => (finResidue ((i : ℤ) + α i) : Fin n)) ↔
      ∀ p : Fin n, Function.Injective fun t : Fin (K + 1) =>
        (t : ℤ) + α (finResidue ((p : ℤ) + t)) :=
  ⟨injective_window_of_injective_finResidue hn, injective_finResidue_of_injective_window hS⟩

/-- The offset-window relation on `T^K`: `u → v` when the word `z ∈ T^{K+1}` with
`z_0 ⋯ z_{K-1} = u` and `z_1 ⋯ z_K = v` exists and satisfies `P`. -/
def offsetWindowRel {T : Type*} {K : ℕ} (P : (Fin (K + 1) → T) → Prop) (u v : Fin K → T) : Prop :=
  ∃ z : Fin (K + 1) → T, (∀ s : Fin K, z s.castSucc = u s ∧ z s.succ = v s) ∧ P z

/-- For `k < n`, the residue of `k` modulo `n` is `k` itself. -/
theorem finResidue_of_lt {n : ℕ} [NeZero n] (k : ℕ) (hk : k < n) :
    (finResidue (k : ℤ) : Fin n) = ⟨k, hk⟩ :=
  finResidue_natCast ⟨k, hk⟩

/-- In a closed walk of the offset-window digraph, the `s`-th letter of the `t`-th vertex is the
first letter of the vertex at `t + s` (modulo `n`). -/
theorem apply_eq_of_closed_offsetWindowRel {T : Type*} {K n : ℕ} [NeZero n] (hK : 0 < K)
    {P : (Fin (K + 1) → T) → Prop} {x : Fin (n + 1) → Fin K → T}
    (hx0 : x 0 = x (Fin.last n)) (hx : ∀ t : Fin n, offsetWindowRel P (x t.castSucc) (x t.succ))
    (t : Fin (n + 1)) (s : Fin K) :
    x t s = x (finResidue ((t : ℤ) + s) : Fin n).castSucc ⟨0, hK⟩ := by
  have hn := NeZero.pos n
  have hO : ∀ (t : ℕ) (ht : t < n) (s : ℕ) (hs : s + 1 < K),
      x ⟨t, by omega⟩ ⟨s + 1, hs⟩ = x ⟨t + 1, by omega⟩ ⟨s, by omega⟩ := by
    intro t ht s hs
    obtain ⟨z, hz, -⟩ := hx ⟨t, ht⟩
    have h1 := (hz ⟨s + 1, hs⟩).1
    have h2 := (hz ⟨s, by omega⟩).2
    have : (Fin.castSucc (⟨s + 1, hs⟩ : Fin K)) = Fin.succ ⟨s, by omega⟩ := Fin.ext (by simp)
    rw [this, h2] at h1
    simp only [Fin.castSucc_mk, Fin.succ_mk] at h1
    exact h1.symm
  have hn0 : x ⟨n, by omega⟩ = x ⟨0, by omega⟩ := hx0.symm
  obtain ⟨t, ht⟩ := t
  obtain ⟨s, hs⟩ := s
  have hxm : ∀ a b : ℤ, a ≡ b [ZMOD n] →
      x (finResidue a : Fin n).castSucc ⟨0, hK⟩ = x (finResidue b).castSucc ⟨0, hK⟩ :=
    fun a b h => by rw [finResidue_eq_iff.mpr h]
  simp only
  induction s generalizing t with
  | zero =>
    rcases Nat.lt_or_ge t n with h | h
    · rw [Nat.cast_zero, add_zero, finResidue_of_lt t h]
      rfl
    · have e : t = n := by omega
      rw [show (⟨t, ht⟩ : Fin (n + 1)) = ⟨n, by omega⟩ from Fin.ext e, hn0,
        hxm _ ((0 : ℕ) : ℤ) (by
          rw [e, Int.modEq_iff_dvd]
          exact ⟨-1, by push_cast; ring⟩), finResidue_of_lt 0 hn]
      rfl
  | succ s ih =>
    rcases Nat.lt_or_ge t n with h | h
    · rw [hO t h s hs, ih (t + 1) (by omega) (by omega)]
      exact hxm _ _ (by
        rw [Int.modEq_iff_dvd]
        exact ⟨0, by push_cast; ring⟩)
    · have e : t = n := by omega
      rw [show (⟨t, ht⟩ : Fin (n + 1)) = ⟨n, by omega⟩ from Fin.ext e, hn0, hO 0 hn s hs,
        ih 1 (by omega) (by omega)]
      exact hxm _ _ (by
        rw [Int.modEq_iff_dvd]
        exact ⟨1, by rw [e]; push_cast; ring⟩)

open scoped Classical in
/-- The words `α ∈ Tⁿ` all of whose cyclic windows of length `K + 1` satisfy `P` correspond to the
closed vertex sequences of length `n` of the offset-window relation on `T^K`. -/
theorem card_cyclicWindows_eq_card_closed {T : Type*} [Fintype T] {K n : ℕ} [NeZero n] (hK : 0 < K)
    (P : (Fin (K + 1) → T) → Prop) :
    #(univ.filter fun α : Fin n → T => ∀ p : Fin n, P fun t => α (finResidue ((p : ℤ) + t))) =
      #(univ.filter fun x : Fin (n + 1) → Fin K → T =>
        x 0 = x (Fin.last n) ∧ ∀ t : Fin n, offsetWindowRel P (x t.castSucc) (x t.succ)) := by
  refine card_bij' (fun α _ t s => α (finResidue ((t : ℤ) + s)))
    (fun x _ t => x t.castSucc ⟨0, hK⟩) ?_ ?_ ?_ ?_
  · intro α hα
    simp only [mem_filter, mem_univ, true_and] at hα ⊢
    refine ⟨?_, fun t => ⟨fun t' => α (finResidue ((t : ℤ) + t')), fun s => ⟨?_, ?_⟩, hα t⟩⟩
    · funext s
      apply congrArg α
      rw [finResidue_eq_iff, Int.modEq_iff_dvd]
      exact ⟨1, by simp⟩
    · simp
    · simp only [Fin.val_succ]
      congr 2
      push_cast
      ring
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨hx0, hx⟩ := hx
    intro p
    obtain ⟨z, hz, hPz⟩ := hx p
    convert hPz using 1
    funext t'
    refine Fin.lastCases ?_ (fun s => ?_) t'
    · have hlast : Fin.last K = (⟨K - 1, by omega⟩ : Fin K).succ := Fin.ext (by simp; omega)
      rw [hlast, (hz _).2, apply_eq_of_closed_offsetWindowRel hK hx0 hx p.succ]
      exact congrArg (fun k : ℤ => x (finResidue k : Fin n).castSucc ⟨0, hK⟩)
        (by simp only [Fin.val_succ]; push_cast; ring)
    · rw [(hz s).1, apply_eq_of_closed_offsetWindowRel hK hx0 hx p.castSucc s]
      simp
  · intro α _
    funext t
    simp [finResidue_natCast]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    funext t s
    exact (apply_eq_of_closed_offsetWindowRel hK hx.1 hx.2 t s).symm

/-- With unit weights, the adjacency matrix of the digraph of a relation is its `0/1` matrix. -/
theorem adjMatrix_ofRel_one_apply {V : Type*} (r : V → V → Prop)
    [Fintype {p : V × V // r p.1 p.2}] (u v : V) [Decidable (r u v)] :
    (FinDigraph.ofRel r).adjMatrix (fun _ => (1 : ℚ)) u v = if r u v then 1 else 0 := by
  classical
  unfold FinDigraph.adjMatrix
  simp only [sum_const, nsmul_eq_mul, mul_one]
  split_ifs with h
  · rw [Nat.cast_eq_one, card_eq_one]
    refine ⟨⟨(u, v), h⟩, ?_⟩
    ext e
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_singleton, FinDigraph.ofRel]
    constructor
    · rintro ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨⟨a, b⟩, hab⟩ - ⟨h1, h2⟩
    simp only [FinDigraph.ofRel] at h1 h2
    subst h1 h2
    exact h hab

open scoped Classical in
/-- With unit weights, `C_D(n)` for the digraph of a relation `r` is the number of closed vertex
sequences `x₀, …, xₙ = x₀` with `r (x_{t-1}) (x_t)`. -/
theorem closedWalkWeight_ofRel_one {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) [Fintype {p : V × V // r p.1 p.2}] (n : ℕ) :
    (FinDigraph.ofRel r).closedWalkWeight (fun _ => (1 : ℚ)) n =
      #(univ.filter fun x : Fin (n + 1) → V =>
        x 0 = x (Fin.last n) ∧ ∀ t : Fin n, r (x t.castSucc) (x t.succ)) := by
  have hprod : ∀ x : Fin (n + 1) → V,
      ∏ t : Fin n, (if r (x t.castSucc) (x t.succ) then (1 : ℚ) else 0) =
        if ∀ t : Fin n, r (x t.castSucc) (x t.succ) then 1 else 0 := fun x => by
    rw [prod_boole]
    congr 1
    simp
  rw [FinDigraph.closedWalkWeight_eq_trace, Matrix.trace]
  simp only [Matrix.diag, matrix_pow_apply_eq_sum_prod, adjMatrix_ofRel_one_apply, hprod]
  rw [card_eq_sum_card_fiberwise (f := fun x => x 0) (t := univ) (by simp), Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_boole]
  congr 2
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.trans h2.symm, h3⟩, h1⟩,
    fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h2, h1.symm.trans h2⟩, h3⟩⟩

/-- A finite set of integers has a positive bound `K` on the differences of its elements. -/
theorem exists_pos_abs_sub_le (S : Finset ℤ) :
    ∃ K : ℕ, 0 < K ∧ ∀ s ∈ S, ∀ s' ∈ S, |s - s'| ≤ K :=
  ⟨2 * S.sup Int.natAbs + 1, by omega, fun s hs s' hs' => by
    have := le_sup (f := Int.natAbs) hs
    have := le_sup (f := Int.natAbs) hs'
    rw [abs_le]
    push_cast
    omega⟩

/-- The offset-window digraph of `S`: vertices `S^K`, an edge `u → v` when the joined word of
length `K + 1` is admissible. -/
def offsetWindowDigraph (S : Finset ℤ) (K : ℕ) :=
  FinDigraph.ofRel (offsetWindowRel (K := K) fun z : Fin (K + 1) → S =>
    Function.Injective fun t : Fin (K + 1) => (t : ℤ) + z t)

open scoped Classical in
/-- For `n > K ≥ 1`, where the elements of `S` differ by at most `K`, `g_S(n) = C_D(n)` for the
offset-window digraph `D` with unit weights. -/
theorem numCyclicBandPerms_eq_closedWalkWeight {S : Finset ℤ} {K n : ℕ} (hK : 0 < K)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, |s - s'| ≤ K) (hn : K < n) :
    (numCyclicBandPerms S n : ℚ) =
      (offsetWindowDigraph S K).closedWalkWeight (fun _ => (1 : ℚ)) n := by
  have : NeZero n := ⟨by omega⟩
  rw [offsetWindowDigraph, closedWalkWeight_ofRel_one, numCyclicBandPerms_eq_card_injective hS hn,
    filter_congr fun α _ => injective_finResidue_iff hS hn α]
  congr 1
  convert card_cyclicWindows_eq_card_closed (T := S) (n := n) hK (fun z : Fin (K + 1) → S =>
    Function.Injective fun t : Fin (K + 1) => (t : ℤ) + z t) using 3

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset Polynomial
/-- **Proposition 4.7.10(a)** (p. 580): for a finite set `S ⊆ ℤ`, the generating function
`∑_{n ≥ 0} f_S(n) λⁿ` of the number `f_S(n)` of permutations `w ∈ 𝔖ₙ` with `w_i - i ∈ S` for all
`i` is rational. -/
@[enumerative_combinatorics "prop_4_7_10a"]
theorem isRationalSeries_numBandPerms (S : Finset ℤ) :
    IsRationalSeries (PowerSeries.mk fun n => (numBandPerms S n : ℚ)) := by
  classical
  set m := S.sup Int.natAbs + 1
  have hm : ∀ s ∈ S, -(m : ℤ) ≤ s ∧ s ≤ m := by
    intro s hs
    have := Finset.le_sup (f := Int.natAbs) hs
    omega
  have hp : 2 * m - 1 + 1 = 2 * m := by omega
  set B := bandPermMatrix S (2 * m - 1)
  refine isRationalSeries_mk_of_eventually_eq (Q := B.charpolyRev) ?_
    (mk_sum_pow_apply_mul_charpolyRev B (bandPermInit S (2 * m - 1)) (bandPermTerm S (2 * m - 1)))
    (2 * m - 1 + 1) 1 fun M hM => ?_
  · rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
    exact one_ne_zero
  · rw [← add_assoc, numBandPerms_eq_card_bandPermWords,
      card_bandPermWords_eq_card_bandPermSeqs hp hm hM, card_bandPermSeqs_eq_sum]

/-- **Proposition 4.7.10(b)** (p. 580): for a finite set `S ⊆ ℤ`, the number `g_S(n)` of
permutations `w ∈ 𝔖ₙ` such that every `w_i - i` is congruent modulo `n` to an element of `S`
agrees, for all large `n`, with the coefficients of `-λ Q'(λ) / Q(λ)` for some `Q ∈ ℚ[λ]` with
`Q(0) = 1` (the book's "if we suitably interpret `g_S(n)` for small `n`"). -/
@[enumerative_combinatorics "prop_4_7_10b"]
theorem isEventuallyLogDerivGF_numCyclicBandPerms (S : Finset ℤ) :
    IsEventuallyLogDerivGF fun n => (numCyclicBandPerms S n : ℚ) := by
  classical
  obtain ⟨K, hK, hS⟩ := exists_pos_abs_sub_le S
  set D := offsetWindowDigraph S K
  refine ⟨(D.adjMatrix fun _ => (1 : ℚ)).charpolyRev, ?_,
    fun n => if n = 0 then 0 else D.closedWalkWeight (fun _ => (1 : ℚ)) n,
    D.mk_closedWalkWeight_mul_charpolyRev _, K + 1, fun n hn => ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
  · simp only
    rw [if_neg (by omega), numCyclicBandPerms_eq_closedWalkWeight hK hS (by omega)]

/-- The first values of `g_S(n)` for `S = {-1, 0, 1}` (Example 4.7.9, p. 580): `g_S(1) = 1` and
`g_S(2) = 2`, whereas `(4.40)` has coefficients `3` and `5`. So the cyclic identity of
Proposition 4.7.10(b) holds only for large `n`. -/
@[enumerative_combinatorics "lem_4_7_p580_band_perms_small"]
theorem numCyclicBandPerms_neg_one_zero_one_one_two :
    numCyclicBandPerms {-1, 0, 1} 1 = 1 ∧ numCyclicBandPerms {-1, 0, 1} 2 = 2 := by
  have h2 (x : ℤ) : ∃ j ∈ ({-1, 0, 1} : Finset ℤ), x ≡ j [ZMOD ((2 : ℕ) : ℤ)] := by
    rcases Int.emod_two_eq_zero_or_one x with h | h
    · exact ⟨0, by simp, h⟩
    · exact ⟨1, by simp, h⟩
  unfold numCyclicBandPerms
  rw [filter_true_of_mem fun _ _ _ => ⟨0, by simp, Int.modEq_one⟩,
    filter_true_of_mem fun _ _ _ => h2 _]
  simp [Fintype.card_perm]

end EnumerativeCombinatorics
