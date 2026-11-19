/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.PlaneForestWord
public import EnumerativeCombinatorics.Tree.DegreeSequence

/-!
# The cycle lemma and Theorem 5.3.10

Proofs of Lemma 5.3.7, the cycle lemma (Example 5.3.8) and Theorem 5.3.10, the number of plane
forests of a given type (EC2 pp. 32-35).

Write `s_c = φ(w₁ ⋯ w_c)` for the prefix weights of a word `w` of length `n` and weight `-k`. The
rotation `w_{c+1} ⋯ w_n w₁ ⋯ w_c` lies in `𝓑*` iff `s_c < s_e` for every `e < c` and
`s_c - k < s_d` for every `c < d < n`. Since each letter has weight at least `-1`, these `c` are
exactly the first indices at which the values `m, m + 1, …, m + k - 1` are attained, where `m` is
the minimum of `s_0, …, s_{n-1}`; hence there are exactly `k` of them (the cycle lemma).

## Main results

* `card_rotate_mem_kstar_lukasiewicz`: the cycle lemma.
* `mem_rotClosure_kstar_lukasiewicz_iff`: Lemma 5.3.7, a word `w ≠ 1` is a conjugate of a word of
  `𝓑*` iff `φ(w) < 0`.
* `PlaneTree.ncard_forestTypeCount_eq`: Theorem 5.3.10, proved by double counting the pairs
  `(u, c)` with `u` of type `r` and `u.rotate c ∈ 𝓑*`.

The other results of EC2 pp. 30-35 on plane forests and Łukasiewicz words are in
`EnumerativeCombinatorics.Tree.PlaneForestWord`. The file ends with witnesses that the
hypotheses of these results can hold.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

open scoped Computability

/-! ### Weights of prefixes and rotations -/

/-- Rotation (more generally, permutation) preserves the weight. -/
theorem lukWeight_eq_of_isRotated {u v : List ℕ} (h : u ~r v) : lukWeight u = lukWeight v := by
  rw [lukWeight_eq_sum_map, lukWeight_eq_sum_map]
  exact (h.perm.map _).sum_eq

/-- A property holds for `u` in every splitting `x = u ++ v` with `v` nonempty iff it holds for
`x.take j` for every `j < x.length`. -/
theorem forall_eq_append_iff_forall_take {x : List ℕ} {P : List ℕ → Prop} :
    (∀ u v, x = u ++ v → v ≠ [] → P u) ↔ ∀ j < x.length, P (x.take j) := by
  constructor
  · intro h j hj
    exact h _ _ (List.take_append_drop j x).symm (by simpa [List.drop_eq_nil_iff] using hj)
  · rintro h u v rfl hv
    simpa [List.take_left'] using h u.length (by simpa using List.length_pos_iff.mpr hv)

/-- The weight of a prefix of the rotation `w.rotate c` splits as the weight of a prefix of
`w.drop c` plus the weight of a prefix of `w.take c`. -/
theorem lukWeight_take_rotate (w : List ℕ) {c : ℕ} (hc : c ≤ w.length) (j : ℕ) :
    lukWeight ((w.rotate c).take j) =
      lukWeight ((w.drop c).take j) + lukWeight ((w.take c).take (j - (w.length - c))) := by
  rw [List.rotate_eq_drop_append_take hc, List.take_append, lukWeight_append, List.length_drop]

/-- A rotation `w.rotate c` lies in `𝓑*` iff the prefix weight `s_c = φ(w₁ ⋯ w_c)` is smaller than
every earlier prefix weight, and `s_c + φ(w)` is smaller than every later one. -/
theorem rotate_mem_kstar_lukasiewicz_iff {w : List ℕ} (hw : lukWeight w < 0) {c : ℕ}
    (hc : c < w.length) :
    w.rotate c ∈ lukasiewicz∗ ↔
      (∀ e < c, lukWeight (w.take c) < lukWeight (w.take e)) ∧
      ∀ d, c < d → d < w.length → lukWeight (w.take c) + lukWeight w < lukWeight (w.take d) := by
  have hrot : lukWeight (w.rotate c) = lukWeight w :=
    lukWeight_eq_of_isRotated (List.IsRotated.forall w c)
  have hA : ∀ j, j ≤ w.length - c →
      lukWeight ((w.rotate c).take j) = lukWeight (w.take (c + j)) - lukWeight (w.take c) := by
    intro j hj
    rw [lukWeight_take_rotate w hc.le, show j - (w.length - c) = 0 by omega, List.take_zero,
      lukWeight_nil, List.take_add, lukWeight_append]
    ring
  have hB : ∀ j, w.length - c ≤ j → j ≤ w.length →
      lukWeight ((w.rotate c).take j) =
        lukWeight w - lukWeight (w.take c) + lukWeight (w.take (j - (w.length - c))) := by
    intro j hj hj'
    have hw' : lukWeight w = lukWeight (w.take c) + lukWeight (w.drop c) := by
      rw [← lukWeight_append, List.take_append_drop]
    rw [lukWeight_take_rotate w hc.le, List.take_of_length_le (by simp; omega), List.take_take,
      show min (j - (w.length - c)) c = j - (w.length - c) by omega, hw']
    ring
  rw [mem_kstar_lukasiewicz_iff, forall_eq_append_iff_forall_take, List.length_rotate]
  simp only [hrot]
  constructor
  · intro h
    refine ⟨fun e he => ?_, fun d hcd hd => ?_⟩
    · have := h (w.length - c + e) (by omega)
      rw [hB (w.length - c + e) (by omega) (by omega),
        show w.length - c + e - (w.length - c) = e by omega] at this
      linarith
    · have := h (d - c) (by omega)
      rw [hA (d - c) (by omega), show c + (d - c) = d by omega] at this
      linarith
  · rintro ⟨h1, h2⟩ j hj
    rcases le_or_gt j (w.length - c) with hjc | hjc
    · rw [hA j hjc]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using hw
      rcases lt_or_eq_of_le (show c + j ≤ w.length by omega) with hcj | hcj
      · have := h2 (c + j) (by omega) hcj
        linarith
      · have := h1 0 (by omega)
        rw [hcj, List.take_length]
        simp only [List.take_zero, lukWeight_nil] at this
        linarith
    · rw [hB j hjc.le hj.le]
      have := h1 (j - (w.length - c)) (by omega)
      linarith

/-! ### The cycle lemma -/

open Classical in
/-- The cycle lemma (Example 5.3.8): if `φ(w) = -k` with `k ≥ 1`, exactly `k` of the indices
`0 ≤ c < m` have `w_{c+1} ⋯ w_m w₁ ⋯ w_c ∈ 𝓑*`, where `w = w₁ ⋯ w_m` (p. 33). -/
@[enumerative_combinatorics "lem_5_3_p33_count_conjugates"]
theorem card_rotate_mem_kstar_lukasiewicz {k : ℕ} (hk : 1 ≤ k)
    {w : List ℕ}
    (hw : lukWeight w = -(k : ℤ)) :
    #((range w.length).filter fun c => w.rotate c ∈ lukasiewicz∗) = k := by
  set f : ℕ → ℤ := fun j => lukWeight (w.take j) with hf
  have hneg : lukWeight w < 0 := by omega
  have hlen : 0 < w.length :=
    List.length_pos_iff.mpr fun h => by simp [h, lukWeight_nil] at hneg
  have hf0 : f 0 = 0 := by simp [hf, lukWeight_nil]
  have hfn : f w.length = -k := by simp [hf, hw]
  have hstep : ∀ j, f j - 1 ≤ f (j + 1) := fun j => lukWeight_take_succ_ge w j
  obtain ⟨d₀, hd₀, hmin⟩ := (range w.length).exists_min_image f ⟨0, mem_range.mpr hlen⟩
  rw [mem_range] at hd₀
  have hmin' : ∀ x < w.length, f d₀ ≤ f x := fun x hx => hmin x (mem_range.mpr hx)
  have hmk : f d₀ ≤ 1 - k := by
    have h1 := hmin' (w.length - 1) (by omega)
    have h2 := hstep (w.length - 1)
    rw [show w.length - 1 + 1 = w.length by omega, hfn] at h2
    linarith
  have hgood : ∀ c ∈ (range w.length).filter (fun c => w.rotate c ∈ lukasiewicz∗),
      c < w.length ∧ (∀ e < c, f c < f e) ∧ ∀ d, c < d → d < w.length → f c + -k < f d := by
    intro c hc
    rw [mem_filter, mem_range] at hc
    have := (rotate_mem_kstar_lukasiewicz_iff hneg hc.1).1 hc.2
    rw [hw] at this
    exact ⟨hc.1, this⟩
  have hk' : (#(Icc (f d₀) (f d₀ + k - 1)) : ℕ) = k := by
    rw [Int.card_Icc]
    omega
  rw [← hk']
  apply card_nbij f
  · intro c hc
    obtain ⟨hc, h1, h2⟩ := hgood c hc
    simp only [coe_Icc, Set.mem_Icc]
    refine ⟨hmin' c hc, ?_⟩
    by_contra hcon
    rcases lt_trichotomy d₀ c with h | rfl | h
    · have := h1 d₀ h
      omega
    · omega
    · have := h2 d₀ h hd₀
      omega
  · intro c hc c' hc' hcc'
    obtain ⟨-, h1, -⟩ := hgood c hc
    obtain ⟨-, h1', -⟩ := hgood c' hc'
    rcases lt_trichotomy c c' with h | h | h
    · have := h1' c h
      omega
    · exact h
    · have := h1 c' h
      omega
  · intro v hv
    simp only [coe_Icc, Set.mem_Icc] at hv
    have hex : ∃ c, f c ≤ v := ⟨d₀, hv.1⟩
    set c := Nat.find hex
    have hcv : f c ≤ v := Nat.find_spec hex
    have hcd : c ≤ d₀ := Nat.find_min' hex hv.1
    have hlt : ∀ e < c, v < f e := fun e he => not_le.mp (Nat.find_min hex he)
    have hfc : f c = v := by
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · rw [h0, hf0] at hcv ⊢
        omega
      · have h1 := hlt (c - 1) (by omega)
        have h2 := hstep (c - 1)
        rw [show c - 1 + 1 = c by omega] at h2
        omega
    refine ⟨c, ?_, hfc⟩
    rw [coe_filter, Set.mem_ofPred_eq, mem_range]
    refine ⟨by omega, (rotate_mem_kstar_lukasiewicz_iff hneg (by omega)).2
      ⟨fun e he => hfc.trans_lt (hlt e he), fun d hcd' hd => ?_⟩⟩
    have := hmin' d hd
    change f c + lukWeight w < f d
    rw [hw]
    omega

/-! ### Lemma 5.3.7 -/

/-- Lemma 5.3.7: a word `w ≠ 1` is a conjugate of some word of `𝓑*` iff `φ(w) < 0` (p. 32; the
book states it for every `w`, which is false for `w = 1`). -/
@[enumerative_combinatorics "lem_5_3_7"]
theorem mem_rotClosure_kstar_lukasiewicz_iff {w : List ℕ}
    (hw : w ≠ []) :
    w ∈ rotClosure lukasiewicz∗ ↔ lukWeight w < 0 := by
  constructor
  · rintro ⟨u, hu, hrot⟩
    have hu0 : u ≠ [] := by
      rintro rfl
      exact hw (List.isRotated_nil_iff'.mp hrot).symm
    rw [← lukWeight_eq_of_isRotated hrot]
    simpa [lukWeight_nil] using (mem_kstar_lukasiewicz_iff u).1 hu [] u rfl hu0
  · intro hneg
    classical
    obtain ⟨k, hk⟩ : ∃ k : ℕ, lukWeight w = -(k : ℤ) := ⟨(-lukWeight w).toNat, by omega⟩
    obtain ⟨c, hc⟩ : ((range w.length).filter fun c => w.rotate c ∈ lukasiewicz∗).Nonempty := by
      rw [← card_pos, card_rotate_mem_kstar_lukasiewicz (by omega) hk]
      omega
    exact ⟨w.rotate c, (mem_filter.1 hc).2, List.IsRotated.forall w c⟩

/-! ### Words of a given type -/

/-- The multinomial coefficient of `r` may be computed over any finset containing its support. -/
theorem multinomial_eq_multinomial_of_support_subset {r : ℕ →₀ ℕ} {s : Finset ℕ}
    (hs : r.support ⊆ s) : r.multinomial = Nat.multinomial s r := by
  rw [Finsupp.multinomial_eq]
  have hzero : ∀ i ∈ s, i ∉ r.support → r i = 0 := fun i _ hi => Finsupp.notMem_support_iff.mp hi
  have hprod : ∏ i ∈ r.support, (r i).factorial = ∏ i ∈ s, (r i).factorial :=
    prod_subset hs fun i hi hi' => by rw [hzero i hi hi', Nat.factorial_zero]
  have hsum : ∑ i ∈ r.support, r i = ∑ i ∈ s, r i := sum_subset hs fun i hi hi' => hzero i hi hi'
  have h1 := Nat.multinomial_spec r.support r
  rw [hprod, hsum, ← Nat.multinomial_spec s r] at h1
  exact Nat.eq_of_mul_eq_mul_left (prod_pos fun i _ => Nat.factorial_pos _) h1

/-- The letters occurring in a word of type `r` are exactly the support of `r`. -/
theorem toFinset_eq_support_of_mem_wordsOfType {r : ℕ →₀ ℕ} {u : List ℕ}
    (hu : u ∈ wordsOfType r) : u.toFinset = r.support := by
  ext i
  rw [List.mem_toFinset, Finsupp.mem_support_iff, ← hu i, ← List.count_pos_iff]
  omega

/-- A word of type `r` has length `∑ rᵢ`. -/
theorem length_eq_of_mem_wordsOfType {r : ℕ →₀ ℕ} {u : List ℕ} (hu : u ∈ wordsOfType r) :
    u.length = r.sum (fun _ m => m) := by
  have h := Finset.sum_list_map_count u fun _ => (1 : ℕ)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
    toFinset_eq_support_of_mem_wordsOfType hu] at h
  rw [h, Finsupp.sum]
  exact sum_congr rfl fun i _ => hu i

/-- A word of type `r` has weight `-∑ (1 - i) rᵢ`. -/
theorem lukWeight_eq_of_mem_wordsOfType {r : ℕ →₀ ℕ} {u : List ℕ} (hu : u ∈ wordsOfType r) :
    lukWeight u = -r.sum (fun i m => (1 - (i : ℤ)) * m) := by
  rw [lukWeight_eq_sum_map, Finset.sum_list_map_count, toFinset_eq_support_of_mem_wordsOfType hu,
    Finsupp.sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hu i, nsmul_eq_mul]
  ring

/-- Every rotation of a word of type `r` is again of type `r`. -/
theorem rotate_mem_wordsOfType {r : ℕ →₀ ℕ} {u : List ℕ} (hu : u ∈ wordsOfType r) (c : ℕ) :
    u.rotate c ∈ wordsOfType r := fun i => by
  rw [(List.IsRotated.forall u c).perm.count_eq i, hu i]

/-- Rotating the word of each pair `(u, c)`, with `u` in a rotation-closed family of words of
length `n` and `c < n`, is a bijection onto the pairs whose word satisfies `p`. -/
theorem card_filter_rotate_eq {T : Finset (List ℕ)} {n : ℕ} (p : List ℕ → Prop)
    [DecidablePred p] (hlen : ∀ u ∈ T, u.length = n) (hrot : ∀ u ∈ T, ∀ c, u.rotate c ∈ T) :
    #((T ×ˢ range n).filter fun q => p (q.1.rotate q.2)) = #(T.filter p ×ˢ range n) := by
  refine card_nbij' (fun q => (q.1.rotate q.2, q.2)) (fun q => (q.1.rotate (n - q.2), q.2))
    ?_ ?_ ?_ ?_
  · rintro ⟨u, c⟩ hq
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hq
    simp only [coe_product, coe_filter, coe_range, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Iio]
    exact ⟨⟨hrot u hq.1.1 c, hq.2⟩, hq.1.2⟩
  · rintro ⟨v, c⟩ hq
    simp only [coe_product, coe_filter, coe_range, Set.mem_prod, Set.mem_ofPred_eq,
      Set.mem_Iio] at hq
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq]
    refine ⟨⟨hrot v hq.1.1 _, hq.2⟩, ?_⟩
    rw [List.rotate_rotate, show n - c + c = n by omega, ← hlen v hq.1.1, List.rotate_length]
    exact hq.1.2
  · rintro ⟨u, c⟩ hq
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hq
    simp only [List.rotate_rotate, Prod.mk.injEq, and_true]
    rw [show c + (n - c) = n by omega, ← hlen u hq.1.1, List.rotate_length]
  · rintro ⟨v, c⟩ hq
    simp only [coe_product, coe_filter, coe_range, Set.mem_prod, Set.mem_ofPred_eq,
      Set.mem_Iio] at hq
    simp only [List.rotate_rotate, Prod.mk.injEq, and_true]
    rw [show n - c + c = n by omega, ← hlen v hq.1.1, List.rotate_length]

/-- The words of the plane forests of type `r` are exactly the words of `𝓑*` of type `r`. -/
theorem forestWord_image_setOf_forestTypeCount (r : ℕ →₀ ℕ) :
    PlaneTree.forestWord '' {σ : PlaneForest | ∀ i, PlaneTree.forestTypeCount i σ = r i} =
      {w | w ∈ wordsOfType r ∧ w ∈ lukasiewicz∗} := by
  ext w
  simp only [Set.mem_image, wordsOfType, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨fun i => by rw [PlaneTree.count_forestWord, hσ i],
      PlaneTree.bijOn_forestWord.mapsTo (Set.mem_univ σ)⟩
  · rintro ⟨hw, hwB⟩
    obtain ⟨σ, -, rfl⟩ := PlaneTree.bijOn_forestWord.surjOn hwB
    exact ⟨σ, fun i => by rw [← PlaneTree.count_forestWord, hw i], rfl⟩

/-! ### Theorem 5.3.10 -/

/-- Theorem 5.3.10: if `∑ rᵢ = n` and `∑ (1 - i) rᵢ = k ≥ 1`, the plane forests of type `r` form a
finite set with `(k / n) (n; r₀, r₁, …)` elements (p. 34). -/
@[enumerative_combinatorics "thm_5_3_10"]
theorem PlaneTree.ncard_forestTypeCount_eq {r : ℕ →₀ ℕ} {n k : ℕ}
    (hk : 1 ≤ k)
    (hn : r.sum (fun _ m => m) = n) (hr : r.sum (fun i m => (1 - (i : ℤ)) * m) = k) :
    {σ : PlaneForest | ∀ i, PlaneTree.forestTypeCount i σ = r i}.Finite ∧
      ({σ : PlaneForest | ∀ i, PlaneTree.forestTypeCount i σ = r i}.ncard : ℚ) =
        k / n * r.multinomial := by
  classical
  set S : Set PlaneForest := {σ | ∀ i, PlaneTree.forestTypeCount i σ = r i} with hS
  set m := r.support.sup id with hm_def
  have hsupp : r.support ⊆ range (m + 1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hm : ∀ i, m < i → r i = 0 := fun i hi =>
    Finsupp.notMem_support_iff.mp fun h => by have := mem_range.mp (hsupp h); omega
  obtain ⟨hfin, hcardT⟩ := ncard_wordsOfType hm
  set T := hfin.toFinset with hT
  have hmemT : ∀ u, u ∈ T ↔ u ∈ wordsOfType r := fun u => hfin.mem_toFinset
  have hlenT : ∀ u ∈ T, u.length = n := fun u hu => by
    rw [length_eq_of_mem_wordsOfType ((hmemT u).1 hu), hn]
  have hwtT : ∀ u ∈ T, lukWeight u = -(k : ℤ) := fun u hu => by
    rw [lukWeight_eq_of_mem_wordsOfType ((hmemT u).1 hu), hr]
  have hrotT : ∀ u ∈ T, ∀ c, u.rotate c ∈ T := fun u hu c =>
    (hmemT _).2 (rotate_mem_wordsOfType ((hmemT u).1 hu) c)
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hz : ∀ i ∈ r.support, r i = 0 := (sum_eq_zero_iff.mp hn :)
    have hempty : r.support = ∅ :=
      eq_empty_of_forall_notMem fun i hi => (Finsupp.mem_support_iff.mp hi) (hz i hi)
    rw [Finsupp.sum, hempty, sum_empty] at hr
    omega
  set W := T.filter (· ∈ lukasiewicz∗) with hW
  have himage : PlaneTree.forestWord '' S = ↑W := by
    rw [hS, forestWord_image_setOf_forestTypeCount]
    ext w
    simp only [Set.mem_ofPred_eq, mem_coe, hW, mem_filter, hmemT]
  have hinj : Set.InjOn PlaneTree.forestWord S :=
    PlaneTree.bijOn_forestWord.injOn.mono (Set.subset_univ _)
  have hSfin : S.Finite := Set.Finite.of_finite_image (himage ▸ W.finite_toSet) hinj
  have hSW : S.ncard = #W := by rw [← hinj.ncard_image, himage, Set.ncard_coe_finset]
  set P := (T ×ˢ range n).filter fun p => p.1.rotate p.2 ∈ lukasiewicz∗ with hP
  have hP1 : #P = #T * k := by
    rw [hP, card_filter, sum_product]
    refine sum_const_nat fun u hu => ?_
    rw [← card_filter, ← hlenT u hu]
    exact card_rotate_mem_kstar_lukasiewicz hk (hwtT u hu)
  have hP2 : #P = #(W ×ˢ range n) := card_filter_rotate_eq (· ∈ lukasiewicz∗) hlenT hrotT
  rw [card_product, card_range, hP1] at hP2
  refine ⟨hSfin, ?_⟩
  rw [hSW, multinomial_eq_multinomial_of_support_subset hsupp, ← hcardT,
    Set.ncard_eq_toFinset_card _ hfin, ← hT]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hq : (#T : ℚ) * k = #W * n := by exact_mod_cast hP2
  field_simp
  linarith

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

/-! ### Witnesses: the hypotheses of these results can hold -/

/-- `x₀ ∈ 𝓑`: the Łukasiewicz words are not vacuous. -/
example : [0] ∈ lukasiewicz := by
  refine ⟨by simp [lukWeight], fun u v h hv => ?_⟩
  rcases List.append_eq_singleton_iff.mp h.symm with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · simp [lukWeight]
  · exact absurd rfl hv

/-- `w = x₀` has `φ(w) = -1`, so it satisfies the hypotheses of the cycle lemma with `k = 1`. -/
example : lukWeight [0] = -((1 : ℕ) : ℤ) := by
  simp [lukWeight]

/-- `r = (1, 0, 0, …)`, `n = k = 1` satisfies the hypotheses of Theorem 5.3.10. -/
example : (Finsupp.single 0 1 : ℕ →₀ ℕ).sum (fun _ m => m) = 1 ∧
    (Finsupp.single 0 1 : ℕ →₀ ℕ).sum (fun i m => (1 - (i : ℤ)) * m) = (1 : ℕ) := by
  simp

end EnumerativeCombinatorics
