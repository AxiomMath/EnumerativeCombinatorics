/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic
public import EnumerativeCombinatorics.Tree.PlaneForestWord

/-!
# Step sequences, Łukasiewicz paths and paths below the diagonal (Proposition 6.2.1)

The step sequence of a plane tree `τ` with `n` vertices is obtained from its preorder degree word
`w(τ) = d₁ d₂ ⋯ d_n` by replacing each degree `d` by `d - 1` and dropping the last letter: the last
vertex in preorder is an endpoint, so `w(τ) = d₁ ⋯ d_{n-1} 0`. Since `w(τ)` is a Łukasiewicz word
and every Łukasiewicz word is the word of a unique plane tree, this is a bijection from plane
`S`-trees with `n` vertices and `m` endpoints onto the step sequences of class (ii) of
Proposition 6.2.1 of Stanley, *Enumerative Combinatorics* Vol. 2 (p. 169).

For the bijections (ii)↔(iv) and (iv)↔(v), a step sequence `i₁ ⋯ i_{n-1}` becomes the Łukasiewicz
path with steps `(1, i_j)`; a Łukasiewicz path becomes a path below the diagonal by replacing each
step `(1, j)` with `(j, 0)` if `j ≥ 0` and with `(0, 1)` if `j = -1`. The bijections themselves,
`exists_bijOn_sTrees_stepSeqs`, `exists_bijOn_stepSeqs_lukPaths` and
`exists_bijOn_lukPaths_diagPaths`, are in `EnumerativeCombinatorics.Tree.PlaneSTree`.

## Main definitions

* `lukStep`: the Łukasiewicz step `(1, i)` of a step `i`;
* `diagStep`, `lukStepOfDiag`: the step maps (iv)→(v) and (v)→(iv);
* `stepSeq`: the step sequence of a plane tree.

## Main results

* `eq_dropLast_append_zero_of_mem_lukasiewicz`: a Łukasiewicz word ends in `0`.
* `exists_word_eq_of_mem_lukasiewicz`: every Łukasiewicz word is the word of a plane tree.
* `stepSeq_mem_stepSeqs`, `stepSeq_injective`, `exists_stepSeq_eq`: `stepSeq` is a bijection onto
  the step sequences.

## Implementation notes

The inverse of the map (iv)→(v) is the linear map `(a, b) ↦ (1, a - b)` on steps, which turns
sums and prefix sums of a path below the diagonal into those of a Łukasiewicz path directly.

## References

* [Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999], Proposition 6.2.1
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### Step sequences and Łukasiewicz paths -/

/-- The Łukasiewicz step `(1, i)` of a step `i`. -/
def lukStep (i : ℤ) : ℤ × ℤ := (1, i)

/-- The map `lukStep` is injective. -/
theorem lukStep_injective : Function.Injective lukStep := fun _ _ h => (Prod.mk.inj h).2

/-- The sum of the Łukasiewicz steps of `l` is `(length l, sum l)`. -/
theorem sum_map_lukStep (l : List ℤ) : (l.map lukStep).sum = ((l.length : ℤ), l.sum) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, lukStep]
    ext <;> simp
    ring

/-- If every step of `p` has first coordinate `1`, then the first coordinate of the sum of `p` is
the length of `p`. -/
theorem sum_fst_of_forall_fst_eq_one (p : List (ℤ × ℤ)) (h : ∀ s ∈ p, s.1 = 1) :
    p.sum.1 = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.sum_cons, Prod.fst_add, List.length_cons]
    rw [h a (by simp), ih fun s hs => h s (by simp [hs])]
    push_cast; ring

/-- If every step of `p` has first coordinate `1`, then `p` is the list of Łukasiewicz steps of its
second coordinates. -/
theorem map_snd_map_lukStep (p : List (ℤ × ℤ)) (h : ∀ s ∈ p, s.1 = 1) :
    (p.map Prod.snd).map lukStep = p := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id p]
  refine List.map_congr_left fun s hs => ?_
  simp [lukStep, ← h s hs]

/-! ### Łukasiewicz paths and paths below the diagonal -/

/-- The step of a path below the diagonal replacing the Łukasiewicz step `(1, j)`: `(0, 1)` if
`j = -1`, and `(j, 0)` otherwise. -/
def diagStep (s : ℤ × ℤ) : ℤ × ℤ := if s.2 = -1 then (0, 1) else (s.2, 0)

/-- The Łukasiewicz step `(1, a - b)` replacing the step `(a, b)` of a path below the diagonal. -/
def lukStepOfDiag (s : ℤ × ℤ) : ℤ × ℤ := (1, s.1 - s.2)

/-- The sum of the steps `lukStepOfDiag` of `q` is `(length q, a - b)`, where `(a, b)` is the sum
of `q`. -/
theorem sum_map_lukStepOfDiag (q : List (ℤ × ℤ)) :
    (q.map lukStepOfDiag).sum = ((q.length : ℤ), q.sum.1 - q.sum.2) := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, lukStepOfDiag]
    ext <;> simp <;> ring

/-- The steps allowed in a path below the diagonal. -/
def IsDiagStep (S : Set ℕ) (s : ℤ × ℤ) : Prop := s = (0, 1) ∨ ∃ k ∈ S, s = ((k : ℤ) - 1, 0)

/-- For a list `q` of steps allowed in a path below the diagonal, where `0 ∉ S`, the number of
steps `(1, -1)` in the image of `q` under `lukStepOfDiag` and the second coordinate of the sum of
`q` both equal the number of steps `(0, 1)` in `q`. -/
theorem count_map_lukStepOfDiag {S : Set ℕ} (hS : 0 ∉ S) (q : List (ℤ × ℤ))
    (h : ∀ s ∈ q, IsDiagStep S s) :
    (q.map lukStepOfDiag).count (1, -1) = q.count (0, 1) ∧ q.sum.2 = q.count (0, 1) := by
  induction q with
  | nil => simp
  | cons a q ih =>
    obtain ⟨ih1, ih2⟩ := ih fun s hs => h s (by simp [hs])
    rcases h a (by simp) with rfl | ⟨k, hk, rfl⟩
    · simp [ih1, ih2, lukStepOfDiag]
      omega
    · have hk0 : k ≠ 0 := fun h0 => hS (h0 ▸ hk)
      have hne : ((k : ℤ) - 1, (0 : ℤ)) ≠ (0, 1) := by simp
      have hne' : lukStepOfDiag ((k : ℤ) - 1, 0) ≠ (1, -1) := by
        simp only [lukStepOfDiag, ne_eq, Prod.mk.injEq, true_and]
        omega
      simp only [List.map_cons, List.count_cons, ih1, List.sum_cons, Prod.snd_add, ih2,
        beq_iff_eq, hne, hne', if_false]
      simp

/-- `lukStepOfDiag` is a left inverse of `diagStep` on Łukasiewicz steps `(1, j)` with `j = -1` or
`j = k - 1` for some `k ∈ S`. -/
theorem lukStepOfDiag_diagStep {S : Set ℕ} {s : ℤ × ℤ}
    (h : s.1 = 1 ∧ (s.2 = -1 ∨ ∃ k ∈ S, s.2 = (k : ℤ) - 1)) :
    lukStepOfDiag (diagStep s) = s := by
  obtain ⟨a, b⟩ := s
  obtain ⟨h1, -⟩ := h
  simp only at h1
  subst h1
  unfold diagStep lukStepOfDiag
  split_ifs with hb
  · simp only at hb; simp [hb]
  · simp

/-- If `0 ∉ S`, then `diagStep` is a left inverse of `lukStepOfDiag` on the steps allowed in a path
below the diagonal. -/
theorem diagStep_lukStepOfDiag {S : Set ℕ} (hS : 0 ∉ S) {s : ℤ × ℤ} (h : IsDiagStep S s) :
    diagStep (lukStepOfDiag s) = s := by
  rcases h with rfl | ⟨k, hk, rfl⟩
  · simp [diagStep, lukStepOfDiag]
  · have hk0 : k ≠ 0 := fun h0 => hS (h0 ▸ hk)
    simp [diagStep, lukStepOfDiag, hk0]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open scoped Computability

/-- A Łukasiewicz word ends in the letter `0`. -/
theorem eq_dropLast_append_zero_of_mem_lukasiewicz {w : List ℕ} (hw : w ∈ lukasiewicz) :
    w = w.dropLast ++ [0] := by
  have hne := ne_nil_of_mem_lukasiewicz hw
  have hsplit := (List.dropLast_append_getLast hne).symm
  have h0 := hw.2 w.dropLast [w.getLast hne] hsplit (by simp)
  have h1 := hw.1
  rw [hsplit, lukWeight_append, lukWeight_cons, lukWeight_nil] at h1
  have : w.getLast hne = 0 := by omega
  rw [← this]
  exact hsplit

/-- Every Łukasiewicz word is the word of a plane tree. -/
theorem exists_word_eq_of_mem_lukasiewicz {w : List ℕ} (hw : w ∈ lukasiewicz) :
    ∃ τ : PlaneTree, τ.word = w := by
  have hstar : w ∈ {w : List ℕ | w ∈ lukasiewicz∗} :=
    Language.mem_kstar.2 ⟨[w], by simp, by simpa using hw⟩
  obtain ⟨σ, -, hσ⟩ := PlaneTree.bijOn_forestWord.surjOn hstar
  have hlen := lukWeight_forestWord σ
  rw [hσ, hw.1] at hlen
  match σ, hlen, hσ with
  | [τ], _, hσ => exact ⟨τ, by simpa [PlaneTree.forestWord] using hσ⟩

/-- The step `d - 1` of a vertex of degree `d`. -/
abbrev degStep (d : ℕ) : ℤ := (d : ℤ) - 1

/-- `degStep` is injective. -/
theorem degStep_injective : Function.Injective degStep := by
  intro a b h
  simp only [degStep] at h
  omega

/-- The step sequence of a plane tree: its word with each degree `d` replaced by `d - 1`, the
last letter (an endpoint) dropped. -/
def stepSeq (τ : PlaneTree) : List ℤ :=
  τ.word.dropLast.map degStep

/-- The sum of the steps of a word is its weight. -/
theorem sum_map_degStep (w : List ℕ) : (w.map degStep).sum = lukWeight w :=
  (lukWeight_eq_sum_map w).symm

/-- The step sequence of a plane `S`-tree with `n` vertices and `m` endpoints lies in class
(ii). -/
theorem stepSeq_mem_stepSeqs {S : Set ℕ} {n m : ℕ} {τ : PlaneTree} (hτ : τ ∈ sTrees S n m) :
    stepSeq τ ∈ stepSeqs S n m := by
  obtain ⟨hS, hn, hm⟩ := hτ
  have hw := PlaneTree.word_mem_lukasiewicz τ
  have hsplit := eq_dropLast_append_zero_of_mem_lukasiewicz hw
  set u := τ.word.dropLast with hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stepSeq, List.length_map, ← hu, List.length_dropLast, length_word, hn]
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · left; rfl
    · right
      refine ⟨a, ?_, rfl⟩
      by_contra haS
      have hc := hS a hpos haS
      rw [← count_word, List.count_eq_zero] at hc
      exact hc (List.dropLast_subset _ ha)
  · have h1 := count_word 0 τ
    rw [hm, hsplit, List.count_append] at h1
    rw [stepSeq, ← hu, show (-1 : ℤ) = degStep 0 from rfl,
      List.count_map_of_injective _ _ degStep_injective]
    simp only [List.count_singleton_self] at h1
    omega
  · intro j
    rw [stepSeq, ← List.map_take, sum_map_degStep]
    have hsplit' : τ.word = u.take j ++ (u.drop j ++ [0]) := by
      rw [← List.append_assoc, List.take_append_drop]; exact hsplit
    exact hw.2 _ _ hsplit' (by simp)
  · have h1 := hw.1
    rw [hsplit, lukWeight_append, lukWeight_cons, lukWeight_nil] at h1
    rw [stepSeq, ← hu, sum_map_degStep]
    omega

/-- `stepSeq` is injective. -/
theorem stepSeq_injective : Function.Injective stepSeq := by
  intro τ τ' h
  have h' : τ.word.dropLast = τ'.word.dropLast :=
    (List.map_injective_iff.2 degStep_injective) h
  apply word_injective
  rw [eq_dropLast_append_zero_of_mem_lukasiewicz (PlaneTree.word_mem_lukasiewicz τ),
    eq_dropLast_append_zero_of_mem_lukasiewicz (PlaneTree.word_mem_lukasiewicz τ'), h']

/-- The degree `i + 1` of a step `i ≥ -1`. -/
def stepDeg (i : ℤ) : ℕ := (i + 1).toNat

/-- For `i ≥ -1`, the step of the degree `stepDeg i` is `i`. -/
theorem degStep_stepDeg {i : ℤ} (hi : -1 ≤ i) : degStep (stepDeg i) = i := by
  simp only [degStep, stepDeg]
  omega

/-- Every step sequence of class (ii) is the step sequence of a plane `S`-tree with `n` vertices
and `m` endpoints. -/
theorem exists_stepSeq_eq {S : Set ℕ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {l : List ℤ}
    (hl : l ∈ stepSeqs S n m) : ∃ τ ∈ sTrees S n m, stepSeq τ = l := by
  obtain ⟨hlen, hmem, hcount, hpre, hsum⟩ := hl
  have hge : ∀ i ∈ l, -1 ≤ i := by
    intro i hi
    rcases hmem i hi with rfl | ⟨k, -, rfl⟩
    · rfl
    · omega
  set u := l.map stepDeg with hu
  have hul : u.map degStep = l := by
    rw [hu, List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun i hi => degStep_stepDeg (hge i hi)
  have hwt : lukWeight u = 0 := by rw [← sum_map_degStep, hul, hsum]
  have hluk : u ++ [0] ∈ lukasiewicz := by
    refine ⟨by rw [lukWeight_append, hwt]; rfl, fun x v hxv hv => ?_⟩
    have hk : x.length ≤ u.length := by
      have := congrArg List.length hxv
      have := List.length_pos_iff.2 hv
      simp at *
      omega
    have hx : x = u.take x.length := by
      have := congrArg (List.take x.length) hxv
      rw [List.take_left, List.take_append_of_le_length hk] at this
      exact this.symm
    rw [hx, ← sum_map_degStep, List.map_take, hul]
    exact hpre _
  obtain ⟨τ, hτ⟩ := exists_word_eq_of_mem_lukasiewicz hluk
  have hdrop : τ.word.dropLast = u := by rw [hτ, List.dropLast_concat]
  refine ⟨τ, ⟨?_, ?_, ?_⟩, by rw [stepSeq, hdrop, hul]⟩
  · intro i hi hiS
    rw [← count_word, hτ, List.count_eq_zero]
    intro hmemi
    rcases List.mem_append.1 hmemi with h | h
    · have := hmem _ (hul ▸ List.mem_map_of_mem h : degStep i ∈ l)
      rcases this with h' | ⟨k, hk, h'⟩
      · simp only [degStep] at h'
        omega
      · have : i = k := by simp only [degStep] at h'; omega
        exact hiS (this ▸ hk)
    · simp at h
      omega
  · rw [← length_word, hτ, List.length_append, hu, List.length_map, hlen]
    simp
    omega
  · rw [← count_word, hτ, List.count_append]
    have : u.count 0 = m - 1 := by
      rw [← List.count_map_of_injective _ _ degStep_injective, hul]
      exact hcount
    simp [this]
    omega

end EnumerativeCombinatorics
