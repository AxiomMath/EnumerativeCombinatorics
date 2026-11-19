/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Tree.PlantedForest

/-!
# Plane forests and Łukasiewicz words (Section 5.3)

Equation (5.49) for plane forests, the letter counts of `w(σ)`, the weight of a product of
Łukasiewicz words, the prefix characterization of `𝓑*`, Lemma 5.3.6 and Lemma 5.3.9
(EC2 pp. 30-34).

The statements about plane forests are proved through the word `w(σ)`: its length is the number
of vertices, its letter counts are the type, and its weight is minus the number of components.
A word `j :: v` is a Łukasiewicz word exactly when `v` is a concatenation of `j` Łukasiewicz
words. Consequently the word of a plane tree is a Łukasiewicz word, and the map sending a plane
forest to its word is a bijection from plane forests onto `lukasiewicz∗`.

## Main results

* `PlaneTree.sum_forestTypeCount_eq`, `PlaneTree.sum_sub_one_mul_forestTypeCount_eq`:
  equation (5.49) for plane forests, `∑ rᵢ(σ) = N(σ)` and `∑ (i - 1) rᵢ(σ) = -k`.
* `PlaneTree.count_forestWord`: `w(σ)` has `rᵢ(σ)` letters `xᵢ`.
* `lukWeight_flatten`: `φ(b₁ ⋯ b_k) = -k` for Łukasiewicz words `bᵢ`.
* `mem_kstar_lukasiewicz_iff`: `w ∈ 𝓑*` iff `φ(u) > φ(w)` whenever `w = uv` with `v ≠ 1`.
* `isVeryPure_lukasiewicz`: Lemma 5.3.6, `𝓑*` is very pure.
* `cons_mem_lukasiewicz_iff`: `j :: v ∈ lukasiewicz` iff `v` is the concatenation of `j`
  Łukasiewicz words.
* `PlaneTree.word_mem_lukasiewicz`: the word of a plane tree is a Łukasiewicz word.
* `word_injective`: a plane tree is determined by its word.
* `PlaneTree.bijOn_forestWord`: Lemma 5.3.9, `PlaneTree.forestWord` is a bijection from plane
  forests onto `lukasiewicz∗`.

## References

* [Stanley, *Enumerative Combinatorics, Vol. 2*][stanley1999], Lemma 5.3.9
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

open scoped Computability

/-! ### Words of plane forests -/

mutual

/-- The word of a plane tree has one letter per vertex. -/
theorem length_word : ∀ t : PlaneTree, t.word.length = t.numVertices
  | .node ts => by
    rw [PlaneTree.word, PlaneTree.numVertices, List.length_cons, length_forestWord ts]
    omega

/-- The word of a plane forest has one letter per vertex. -/
theorem length_forestWord :
    ∀ σ : PlaneForest, (PlaneTree.forestWord σ).length = PlaneTree.forestNumVertices σ
  | [] => by simp [PlaneTree.forestWord, PlaneTree.forestNumVertices]
  | t :: ts => by
    rw [PlaneTree.forestWord, PlaneTree.forestNumVertices, List.length_append, length_word t,
      length_forestWord ts]

end

mutual

/-- The word of a plane tree has `rᵢ` letters `xᵢ`. -/
theorem count_word (i : ℕ) : ∀ t : PlaneTree, t.word.count i = t.typeCount i
  | .node ts => by
    rw [PlaneTree.word, PlaneTree.typeCount, List.count_cons, count_forestWord_eq i ts]
    by_cases h : ts.length = i <;> simp [h, add_comm]

/-- The word of a plane forest has `rᵢ` letters `xᵢ`. -/
theorem count_forestWord_eq (i : ℕ) :
    ∀ σ : PlaneForest, (PlaneTree.forestWord σ).count i = PlaneTree.forestTypeCount i σ
  | [] => by simp [PlaneTree.forestWord, PlaneTree.forestTypeCount]
  | t :: ts => by
    rw [PlaneTree.forestWord, PlaneTree.forestTypeCount, List.count_append, count_word i t,
      count_forestWord_eq i ts]

end

/-- The word `w(σ)` has exactly `rᵢ(σ)` letters `xᵢ` (p. 34). -/
@[enumerative_combinatorics "lem_5_3_p34_word_letters"]
theorem PlaneTree.count_forestWord (σ : PlaneForest) (i : ℕ) :
    (PlaneTree.forestWord σ).count i = PlaneTree.forestTypeCount i σ :=
  count_forestWord_eq i σ

/-- A plane tree has at least one vertex. -/
theorem one_le_numVertices (t : PlaneTree) : 1 ≤ t.numVertices := by
  cases t
  rw [PlaneTree.numVertices]
  omega

/-- A plane forest has at most as many components as vertices. -/
theorem length_le_forestNumVertices :
    ∀ σ : PlaneForest, σ.length ≤ PlaneTree.forestNumVertices σ
  | [] => by simp [PlaneTree.forestNumVertices]
  | t :: ts => by
    have := one_le_numVertices t
    have := length_le_forestNumVertices ts
    rw [PlaneTree.forestNumVertices, List.length_cons]
    omega

mutual

/-- Every letter of the word of a plane tree is less than its number of vertices. -/
theorem lt_numVertices_of_mem_word : ∀ t : PlaneTree, ∀ x ∈ t.word, x < t.numVertices
  | .node ts, x, hx => by
    rw [PlaneTree.word, List.mem_cons] at hx
    rw [PlaneTree.numVertices]
    rcases hx with rfl | hx
    · have := length_le_forestNumVertices ts
      omega
    · have := le_forestNumVertices_of_mem_forestWord ts x hx
      omega

/-- Every letter of the word of a plane forest is at most its number of vertices. -/
theorem le_forestNumVertices_of_mem_forestWord :
    ∀ σ : PlaneForest, ∀ x ∈ PlaneTree.forestWord σ, x ≤ PlaneTree.forestNumVertices σ
  | [], x, hx => by simp [PlaneTree.forestWord] at hx
  | t :: ts, x, hx => by
    rw [PlaneTree.forestWord, List.mem_append] at hx
    rw [PlaneTree.forestNumVertices]
    rcases hx with hx | hx
    · have := lt_numVertices_of_mem_word t x hx
      omega
    · have := le_forestNumVertices_of_mem_forestWord ts x hx
      omega

end

/-! ### The weight `φ` -/

/-- The weight `φ(w)` is the sum of `i - 1` over the letters `xᵢ` of `w`. -/
theorem lukWeight_eq_sum_map (w : List ℕ) :
    lukWeight w = (List.map (fun i : ℕ => (i : ℤ) - 1) w).sum := by
  induction w with
  | nil => rfl
  | cons a w ih => simp_all [lukWeight]

/-- The empty word has weight `0`. -/
@[simp]
theorem lukWeight_nil : lukWeight [] = 0 := rfl

/-- Prepending the letter `a` adds `a - 1` to the weight of a word. -/
theorem lukWeight_cons (a : ℕ) (w : List ℕ) : lukWeight (a :: w) = (a : ℤ) - 1 + lukWeight w := by
  simp [lukWeight_eq_sum_map]

/-- The weight of a concatenation is the sum of the weights. -/
theorem lukWeight_append (u v : List ℕ) : lukWeight (u ++ v) = lukWeight u + lukWeight v := by
  simp [lukWeight_eq_sum_map]

mutual

/-- The word of a plane tree has weight `-1`. -/
theorem lukWeight_word : ∀ t : PlaneTree, lukWeight t.word = -1
  | .node ts => by
    rw [PlaneTree.word, lukWeight_cons, lukWeight_forestWord ts]
    ring

/-- The word of a plane forest with `k` components has weight `-k`. -/
theorem lukWeight_forestWord :
    ∀ σ : PlaneForest, lukWeight (PlaneTree.forestWord σ) = -(σ.length : ℤ)
  | [] => by simp [PlaneTree.forestWord]
  | t :: ts => by
    rw [PlaneTree.forestWord, lukWeight_append, lukWeight_word t, lukWeight_forestWord ts]
    push_cast [List.length_cons]
    ring

end

/-- A sum over the letters of a word, regrouped by letter over any finset containing them. -/
theorem sum_map_eq_sum_count {M : Type*} [AddCommMonoid M] (w : List ℕ) (s : Finset ℕ)
    (hs : ∀ x ∈ w, x ∈ s) (f : ℕ → M) :
    (w.map f).sum = ∑ i ∈ s, w.count i • f i := by
  rw [Finset.sum_list_map_count]
  refine Finset.sum_subset (fun x hx => hs x (List.mem_toFinset.mp hx)) fun x _ hx => ?_
  rw [List.count_eq_zero_of_not_mem (fun h => hx (List.mem_toFinset.mpr h)), zero_smul]

/-- Equation (5.49), first half, for plane forests: `∑_{i=0}^{N(σ)} rᵢ(σ) = N(σ)` (p. 30). -/
@[enumerative_combinatorics "lem_5_3_p30_plane_type_sum"]
theorem PlaneTree.sum_forestTypeCount_eq (σ : PlaneForest) :
    ∑ i ∈ range (PlaneTree.forestNumVertices σ + 1), PlaneTree.forestTypeCount i σ =
      PlaneTree.forestNumVertices σ := by
  have h := sum_map_eq_sum_count (PlaneTree.forestWord σ)
    (range (PlaneTree.forestNumVertices σ + 1))
    (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (le_forestNumVertices_of_mem_forestWord σ x hx)))
    (fun _ => (1 : ℕ))
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, count_forestWord_eq] at h
  rw [← h, length_forestWord]

/-- Equation (5.49), second half, for plane forests: a plane forest `σ` with `k` components has
`∑_{i=0}^{N(σ)} (i - 1) rᵢ(σ) = -k` in `ℤ` (p. 30). -/
@[enumerative_combinatorics "lem_5_3_p30_plane_type_condition"]
theorem PlaneTree.sum_sub_one_mul_forestTypeCount_eq
    (σ : PlaneForest) :
    ∑ i ∈ range (PlaneTree.forestNumVertices σ + 1),
        ((i : ℤ) - 1) * PlaneTree.forestTypeCount i σ = -(σ.length : ℤ) := by
  have h := sum_map_eq_sum_count (PlaneTree.forestWord σ)
    (range (PlaneTree.forestNumVertices σ + 1))
    (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (le_forestNumVertices_of_mem_forestWord σ x hx)))
    (fun i => (i : ℤ) - 1)
  rw [← lukWeight_forestWord σ, lukWeight_eq_sum_map, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [count_forestWord_eq, nsmul_eq_mul, mul_comm]

/-! ### Łukasiewicz words -/

/-- A Łukasiewicz word is nonempty. -/
theorem ne_nil_of_mem_lukasiewicz {b : List ℕ} (hb : b ∈ lukasiewicz) : b ≠ [] := by
  rintro rfl
  simpa using hb.1

/-- Extending a prefix by one letter lowers its weight by at most one. -/
theorem lukWeight_take_succ_ge (w : List ℕ) (n : ℕ) :
    lukWeight (w.take n) - 1 ≤ lukWeight (w.take (n + 1)) := by
  rw [List.take_add_one, lukWeight_append]
  cases w[n]? with
  | none => simp
  | some a =>
    simp only [Option.toList_some, lukWeight_cons, lukWeight_nil]
    omega

/-- `𝓑` is a prefix code: of two Łukasiewicz words, neither is a proper prefix of the other. -/
theorem eq_of_append_eq_append_of_mem_lukasiewicz {b₁ b₂ r₁ r₂ : List ℕ}
    (h₁ : b₁ ∈ lukasiewicz) (h₂ : b₂ ∈ lukasiewicz) (h : b₁ ++ r₁ = b₂ ++ r₂) : b₁ = b₂ := by
  rcases List.append_eq_append_iff.mp h with ⟨a, rfl, -⟩ | ⟨a, rfl, -⟩
  · by_cases ha : a = []
    · simp [ha]
    · have := h₂.2 b₁ a rfl ha
      linarith [h₁.1]
  · by_cases ha : a = []
    · simp [ha]
    · have := h₁.2 b₂ a rfl ha
      linarith [h₂.1]

/-- `φ(b₁ ⋯ b_k) = -k` for `k ≥ 0` and `b₁, …, b_k ∈ 𝓑` (p. 31). -/
@[enumerative_combinatorics "lem_5_3_p31_weight_kstar"]
theorem lukWeight_flatten (L : List (List ℕ))
    (hL : ∀ b ∈ L, b ∈ lukasiewicz) :
    lukWeight L.flatten = -(L.length : ℤ) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.flatten_cons, lukWeight_append, (hL b List.mem_cons_self).1,
      ih fun c hc => hL c (List.mem_cons_of_mem _ hc)]
    push_cast [List.length_cons]
    ring

/-- Every proper prefix of a product of Łukasiewicz words has larger weight than the product. -/
theorem lukWeight_flatten_lt (L : List (List ℕ)) (hL : ∀ b ∈ L, b ∈ lukasiewicz) :
    ∀ u v, L.flatten = u ++ v → v ≠ [] → lukWeight L.flatten < lukWeight u := by
  induction L with
  | nil =>
    intro u v h hv
    simp only [List.flatten_nil, List.nil_eq, List.append_eq_nil_iff] at h
    exact absurd h.2 hv
  | cons b L ih =>
    intro u v h hv
    have hb := hL b List.mem_cons_self
    have hL' : ∀ c ∈ L, c ∈ lukasiewicz := fun c hc => hL c (List.mem_cons_of_mem _ hc)
    rw [List.flatten_cons] at h ⊢
    rw [lukWeight_append, hb.1]
    rcases List.append_eq_append_iff.mp h with ⟨a, rfl, ha⟩ | ⟨a, rfl, rfl⟩
    · have := ih hL' a v ha hv
      rw [lukWeight_append, hb.1]
      linarith
    · rw [lukWeight_flatten L hL']
      by_cases ha : a = []
      · subst ha
        simp only [List.append_nil] at hb ⊢
        rw [hb.1]
        have hLne : L ≠ [] := by
          rintro rfl
          simp at hv
        have : (1 : ℤ) ≤ L.length := by exact_mod_cast List.length_pos_iff.mpr hLne
        linarith
      · have := hb.2 u a rfl ha
        have : (0 : ℤ) ≤ L.length := by positivity
        linarith

/-- A prefix of weight `-1` whose proper prefixes all have nonnegative weight is a Łukasiewicz
word. -/
theorem take_mem_lukasiewicz_of_forall_nonneg {w : List ℕ} {n : ℕ}
    (hb1 : lukWeight (w.take n) = -1) (hmin : ∀ m < n, 0 ≤ lukWeight (w.take m)) :
    w.take n ∈ lukasiewicz := by
  refine ⟨hb1, fun u v huv hv => ?_⟩
  have hu : u = (w.take n).take u.length := List.prefix_iff_eq_take.mp ⟨v, huv.symm⟩
  have hlen : u.length < n := by
    have h1 := congrArg List.length huv
    rw [List.length_append, List.length_take] at h1
    have := List.length_pos_iff.mpr hv
    omega
  rw [hu, List.take_take, min_eq_left hlen.le]
  exact hmin _ hlen

/-- If every proper prefix of `w` has weight larger than `w`, then `w ∈ 𝓑*`. -/
theorem mem_kstar_lukasiewicz_of_forall_lt (w : List ℕ)
    (H : ∀ u v, w = u ++ v → v ≠ [] → lukWeight w < lukWeight u) : w ∈ lukasiewicz∗ := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ N ih =>
  by_cases hw : w = []
  · subst hw
    exact Language.mem_kstar.mpr ⟨[], rfl, by simp⟩
  have hw0 : lukWeight w < 0 := by simpa using H [] w rfl hw
  have hex : ∃ n, lukWeight (w.take n) < 0 := ⟨w.length, by rwa [List.take_length]⟩
  classical
  set n := Nat.find hex
  have hspec : lukWeight (w.take n) < 0 := Nat.find_spec hex
  have hmin : ∀ m < n, 0 ≤ lukWeight (w.take m) := fun m hm => not_lt.mp (Nat.find_min hex hm)
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at hspec
    simp at hspec
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hb1 : lukWeight (w.take n) = -1 := by
    have h1 := lukWeight_take_succ_ge w m
    have h2 := hmin m (by omega)
    rw [← hm] at h1
    omega
  have hb : w.take n ∈ lukasiewicz := take_mem_lukasiewicz_of_forall_nonneg hb1 hmin
  have hr : w.drop n ∈ lukasiewicz∗ := by
    refine ih (w.drop n).length ?_ (w.drop n) ?_ rfl
    · rw [List.length_drop, ← hn]
      have := List.length_pos_iff.mpr hw
      omega
    · intro u v huv hv
      have h := H (w.take n ++ u) v
        (by rw [List.append_assoc, ← huv, List.take_append_drop]) hv
      have hw' : lukWeight w = lukWeight (w.take n) + lukWeight (w.drop n) := by
        rw [← lukWeight_append, List.take_append_drop]
      rw [lukWeight_append] at h
      linarith
  obtain ⟨L, hL, hLmem⟩ := Language.mem_kstar.mp hr
  refine Language.mem_kstar.mpr ⟨w.take n :: L, ?_, List.forall_mem_cons.mpr ⟨hb, hLmem⟩⟩
  rw [List.flatten_cons, ← hL, List.take_append_drop]

/-- `w ∈ 𝓑*` iff `φ(u) > φ(w)` for every factorization `w = uv` with `v ≠ 1` (p. 32). -/
@[enumerative_combinatorics "lem_5_3_p32_kstar_iff"]
theorem mem_kstar_lukasiewicz_iff (w : List ℕ) :
    w ∈ lukasiewicz∗ ↔ ∀ u v, w = u ++ v → v ≠ [] → lukWeight w < lukWeight u := by
  refine ⟨fun hw => ?_, mem_kstar_lukasiewicz_of_forall_lt w⟩
  obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
  exact lukWeight_flatten_lt L hL

/-- A prefix `x` of `b₁ ⋯ b_k` is `b₁ ⋯ b_j p` with `p` empty or a nonempty proper prefix of some
`bᵢ`. -/
theorem exists_eq_flatten_take_append_of_append_eq_flatten {α : Type*} (L : List (List α)) :
    ∀ x y : List α, x ++ y = L.flatten →
      ∃ j p, x = (L.take j).flatten ++ p ∧ (p = [] ∨ ∃ b ∈ L, ∃ q, b = p ++ q ∧ q ≠ []) := by
  induction L with
  | nil =>
    intro x y h
    simp only [List.flatten_nil, List.append_eq_nil_iff] at h
    exact ⟨0, [], by simp [h.1], Or.inl rfl⟩
  | cons b L ih =>
    intro x y h
    rw [List.flatten_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a, rfl, -⟩ | ⟨a, rfl, ha⟩
    · by_cases ha : a = []
      · subst ha
        exact ⟨1, [], by simp, Or.inl rfl⟩
      · exact ⟨0, x, by simp, Or.inr ⟨x ++ a, List.mem_cons_self, a, rfl, ha⟩⟩
    · obtain ⟨j, p, hj, hp⟩ := ih a y ha.symm
      refine ⟨j + 1, p, ?_, ?_⟩
      · rw [List.take_succ_cons, List.flatten_cons, hj, List.append_assoc]
      · exact hp.imp_right fun ⟨c, hc, q, hcq, hq⟩ => ⟨c, List.mem_cons_of_mem _ hc, q, hcq, hq⟩

/-- The set `𝓑` of Łukasiewicz words is uniquely decodable: every word of `𝓑*` factors uniquely
as a product of Łukasiewicz words. -/
theorem uniquelyDecodable_lukasiewicz :
    InformationTheory.UniquelyDecodable (lukasiewicz : Set (List ℕ)) := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ h₂ h
    cases L₂ with
    | nil => rfl
    | cons b L₂ =>
      exfalso
      simp only [List.flatten_nil, List.flatten_cons, List.nil_eq, List.append_eq_nil_iff] at h
      exact ne_nil_of_mem_lukasiewicz (h₂ b List.mem_cons_self) h.1
  | cons b₁ L₁ ih =>
    intro L₂ h₁ h₂ h
    cases L₂ with
    | nil =>
      exfalso
      simp only [List.flatten_nil, List.flatten_cons, List.append_eq_nil_iff] at h
      exact ne_nil_of_mem_lukasiewicz (h₁ b₁ List.mem_cons_self) h.1
    | cons b₂ L₂ =>
      rw [List.flatten_cons, List.flatten_cons] at h
      have hb : b₁ = b₂ := eq_of_append_eq_append_of_mem_lukasiewicz
        (h₁ b₁ List.mem_cons_self) (h₂ b₂ List.mem_cons_self) h
      subst hb
      rw [ih L₂ (fun c hc => h₁ c (List.mem_cons_of_mem _ hc))
        (fun c hc => h₂ c (List.mem_cons_of_mem _ hc)) (List.append_cancel_left h)]

/-- `𝓑*` has unique circular factorization. -/
theorem hasUCF_lukasiewicz : HasUCF lukasiewicz := by
  intro L hL x y hxy hyx
  obtain ⟨j, p, rfl, hp⟩ := exists_eq_flatten_take_append_of_append_eq_flatten L _ y hxy
  rcases hp with rfl | ⟨b, hbL, q, hb, hq⟩
  · exact ⟨j, List.append_nil _⟩
  by_cases hp0 : p = []
  · exact ⟨j, by rw [hp0, List.append_nil]⟩
  exfalso
  have h1 := (mem_kstar_lukasiewicz_iff _).mp hyx (y ++ (L.take j).flatten) p
    (by rw [List.append_assoc]) hp0
  have h2 := (hL b hbL).2 p q hb hq
  rw [lukWeight_append, lukWeight_append, lukWeight_append] at h1
  linarith

/-- Lemma 5.3.6: `𝓑*` is very pure; in particular it is freely generated by `𝓑` (p. 32). -/
@[enumerative_combinatorics "lem_5_3_6"]
theorem isVeryPure_lukasiewicz : IsVeryPure lukasiewicz :=
  ⟨uniquelyDecodable_lukasiewicz, hasUCF_lukasiewicz⟩

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

open scoped Computability

/-- `x_j v ∈ 𝓑` iff `v = b₁ ⋯ b_j` for some `b₁, …, b_j ∈ 𝓑` (p. 34). -/
@[enumerative_combinatorics "lem_5_3_p34_luk_first_letter"]
theorem cons_mem_lukasiewicz_iff (j : ℕ) (v : List ℕ) :
    j :: v ∈ lukasiewicz ↔
      ∃ L : List (List ℕ), L.length = j ∧ (∀ b ∈ L, b ∈ lukasiewicz) ∧ v = L.flatten := by
  constructor
  · rintro ⟨hw, hpre⟩
    rw [lukWeight_cons] at hw
    have hstar : v ∈ lukasiewicz∗ := by
      rw [mem_kstar_lukasiewicz_iff]
      intro u u' huv hu'
      have := hpre (j :: u) u' (by simp [huv]) hu'
      rw [lukWeight_cons] at this
      omega
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.1 hstar
    refine ⟨L, ?_, hL, rfl⟩
    have := lukWeight_flatten L hL
    omega
  · rintro ⟨L, rfl, hL, rfl⟩
    have hv := lukWeight_flatten L hL
    have hstar : L.flatten ∈ lukasiewicz∗ := Language.mem_kstar.2 ⟨L, rfl, hL⟩
    refine ⟨by rw [lukWeight_cons]; omega, ?_⟩
    rintro (_ | ⟨a, u⟩) q hpq hq
    · simp [lukWeight_nil]
    · simp only [List.cons_append, List.cons.injEq] at hpq
      obtain ⟨rfl, huq⟩ := hpq
      have := (mem_kstar_lukasiewicz_iff _).1 hstar u q huq hq
      rw [lukWeight_cons]
      omega

/-- The word of a plane forest is the concatenation of the words of its trees. -/
theorem forestWord_eq_flatten (σ : PlaneForest) :
    PlaneTree.forestWord σ = (σ.map PlaneTree.word).flatten := by
  induction σ with
  | nil => simp [PlaneTree.forestWord]
  | cons t ts ih => simp [PlaneTree.forestWord, ih]

/-- The word of the plane tree with subtrees `ts` is the number of subtrees followed by the
concatenation of the words of the subtrees. -/
theorem word_node (ts : List PlaneTree) :
    (PlaneTree.node ts).word = ts.length :: (ts.map PlaneTree.word).flatten := by
  rw [PlaneTree.word, forestWord_eq_flatten]

/-- The word of every plane tree is a Łukasiewicz word. -/
theorem word_mem_lukasiewicz' : ∀ τ : PlaneTree, τ.word ∈ lukasiewicz
  | .node ts => by
    rw [word_node, cons_mem_lukasiewicz_iff]
    refine ⟨ts.map PlaneTree.word, by simp, ?_, rfl⟩
    intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
    have : sizeOf t < sizeOf ts := List.sizeOf_lt_of_mem ht
    exact word_mem_lukasiewicz' t

/-- The word `w(τ)` of every plane tree `τ` is a Łukasiewicz word (p. 34). -/
@[enumerative_combinatorics "lem_5_3_p34_tree_word_luk"]
theorem PlaneTree.word_mem_lukasiewicz (τ : PlaneTree) :
    τ.word ∈ lukasiewicz :=
  word_mem_lukasiewicz' τ

/-- Every word of a list of plane trees is a Łukasiewicz word. -/
theorem forall_mem_map_word_mem_lukasiewicz (ts : List PlaneTree) :
    ∀ b ∈ ts.map PlaneTree.word, b ∈ lukasiewicz :=
  List.forall_mem_map.2 fun t _ => PlaneTree.word_mem_lukasiewicz t

/-- The word of a plane forest lies in `lukasiewicz∗`. -/
theorem forestWord_mem_kstar (σ : PlaneForest) : PlaneTree.forestWord σ ∈ lukasiewicz∗ :=
  forestWord_eq_flatten σ ▸ Language.mem_kstar.2 ⟨_, rfl, forall_mem_map_word_mem_lukasiewicz σ⟩

/-- Two lists of plane trees with the same list of words are equal, provided each tree of the
first list is determined by its word. -/
theorem map_word_injective_aux :
    ∀ ts ts' : List PlaneTree, (∀ t ∈ ts, ∀ t', t.word = t'.word → t = t') →
      ts.map PlaneTree.word = ts'.map PlaneTree.word → ts = ts'
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | t :: ts, t' :: ts', H, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [H t (by simp) t' h.1,
      map_word_injective_aux ts ts' (fun s hs => H s (by simp [hs])) h.2]

/-- If two lists of plane trees have the same concatenated word, then they have the same list
of words. -/
theorem map_word_eq_of_flatten_eq {ts ts' : List PlaneTree}
    (h : (ts.map PlaneTree.word).flatten = (ts'.map PlaneTree.word).flatten) :
    ts.map PlaneTree.word = ts'.map PlaneTree.word :=
  isVeryPure_lukasiewicz.1 _ _ (forall_mem_map_word_mem_lukasiewicz ts)
    (forall_mem_map_word_mem_lukasiewicz ts') h

/-- A plane tree is determined by its word. -/
theorem word_injective : ∀ t t' : PlaneTree, t.word = t'.word → t = t'
  | .node ts, .node ts', h => by
    rw [word_node, word_node, List.cons.injEq] at h
    rw [map_word_injective_aux ts ts' (fun s hs s' hss' => ?_) (map_word_eq_of_flatten_eq h.2)]
    have : sizeOf s < sizeOf ts := List.sizeOf_lt_of_mem hs
    exact word_injective s s' hss'

/-- Every word of `lukasiewicz∗` of length less than `n` is the word of some plane forest. -/
theorem exists_forestWord_eq (n : ℕ) :
    ∀ u ∈ lukasiewicz∗, u.length < n → ∃ σ : PlaneForest, PlaneTree.forestWord σ = u := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro u hu hlen
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.1 hu
    clear hu
    induction L with
    | nil => exact ⟨[], rfl⟩
    | cons b L' ihL =>
      simp only [List.flatten_cons, List.length_append] at hlen
      obtain ⟨σ, hσ⟩ := ihL (fun c hc => hL c (by simp [hc])) (by omega)
      have hb := hL b (by simp)
      obtain ⟨j, v, rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_lukasiewicz hb)
      obtain ⟨M, hMlen, hM, rfl⟩ := (cons_mem_lukasiewicz_iff j v).1 hb
      simp only [List.length_cons] at hlen
      obtain ⟨ρ, hρ⟩ := ih M.flatten (Language.mem_kstar.2 ⟨M, rfl, hM⟩) (by omega)
      have hρlen : ρ.length = j := by
        have h1 := lukWeight_flatten M hM
        have h2 := lukWeight_flatten _ (forall_mem_map_word_mem_lukasiewicz ρ)
        rw [← forestWord_eq_flatten, hρ, h1, List.length_map] at h2
        omega
      refine ⟨PlaneTree.node ρ :: σ, ?_⟩
      rw [PlaneTree.forestWord, hσ, PlaneTree.word, hρ, hρlen, List.flatten_cons,
        List.cons_append]

/-- Lemma 5.3.9: `σ ↦ w(σ)` is a bijection from the set of plane forests onto `𝓑*` (p. 34). -/
@[enumerative_combinatorics "lem_5_3_9"]
theorem PlaneTree.bijOn_forestWord :
    Set.BijOn PlaneTree.forestWord Set.univ {w | w ∈ lukasiewicz∗} := by
  refine ⟨fun σ _ => forestWord_mem_kstar σ, ?_, ?_⟩
  · intro σ _ σ' _ h
    rw [forestWord_eq_flatten, forestWord_eq_flatten] at h
    exact map_word_injective_aux σ σ' (fun t _ t' ht => word_injective t t' ht)
      (map_word_eq_of_flatten_eq h)
  · intro u hu
    obtain ⟨σ, hσ⟩ := exists_forestWord_eq (u.length + 1) u hu (by omega)
    exact ⟨σ, Set.mem_univ _, hσ⟩

end EnumerativeCombinatorics
