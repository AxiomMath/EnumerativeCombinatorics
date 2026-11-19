/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.RotheDiagram
public import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# Decreasing subsequences and pattern avoidance

Section 1.5 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 48-51): permutations with no
decreasing subsequence of length three are counted by the Catalan numbers through the lattice
path `L_w` (equation (1.52)); a permutation is `132`-avoiding exactly when its diagram is the
Ferrers diagram of a sequence `λ₁ ≥ ⋯ ≥ λₙ ≥ 0` with `λᵢ ≤ n - i`; every pattern `u ∈ S₃` is
avoided by `C_n` permutations; and Proposition 1.5.1 refines the `132` count by inversions.

Patterns are permutations of `Fin k` read as words, so `132` is `Equiv.swap 1 2 : Perm (Fin 3)`
(the word `0 2 1`) and `321` is `Equiv.swap 0 2` (the word `2 1 0`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-! ### Words `U^(μ₁ - μ₀) D ⋯ U^(μₙ - μ_{n-1}) D` and Dyck words -/

/-- The word `U^(μ₁ - μ₀) D U^(μ₂ - μ₁) D ⋯ U^(μₙ - μ_{n-1}) D` of a sequence `μ`. -/
def dyckPathOf (n : ℕ) (μ : ℕ → ℕ) : List DyckStep :=
  (List.range n).flatMap fun i => List.replicate (μ (i + 1) - μ i) DyckStep.U ++ [DyckStep.D]

/-- The sequences `0 = μ₀ ≤ μ₁ ≤ ⋯ ≤ μₙ = n` with `μᵢ ≥ i`: the heights of the `D` steps of
the Dyck words of semilength `n`. -/
def IsDyckHeightSeq (n : ℕ) (μ : ℕ → ℕ) : Prop :=
  μ 0 = 0 ∧ (∀ i < n, μ i ≤ μ (i + 1)) ∧ (∀ i ≤ n, i ≤ μ i) ∧ μ n = n

/-- The word of a sequence on zero steps is empty. -/
theorem dyckPathOf_zero (μ : ℕ → ℕ) : dyckPathOf 0 μ = [] := rfl

/-- The word on `n + 1` steps is the word on `n` steps followed by `U^(μ_{n+1} - μ_n) D`. -/
theorem dyckPathOf_succ (n : ℕ) (μ : ℕ → ℕ) :
    dyckPathOf (n + 1) μ =
      dyckPathOf n μ ++ (List.replicate (μ (n + 1) - μ n) DyckStep.U ++ [DyckStep.D]) := by
  simp [dyckPathOf, List.range_succ, List.flatMap_append]

/-- The word on `n + 1` steps is `U^(μ₁ - μ₀) D` followed by the word of the shifted sequence
`i ↦ μ (i + 1)` on `n` steps. -/
theorem dyckPathOf_succ' (n : ℕ) (μ : ℕ → ℕ) :
    dyckPathOf (n + 1) μ =
      (List.replicate (μ 1 - μ 0) DyckStep.U ++ [DyckStep.D]) ++
        dyckPathOf n (fun i => μ (i + 1)) := by
  simp [dyckPathOf, List.range_succ_eq_map, List.flatMap_map]

/-- The word on `n` steps depends only on the values `μ 0, …, μ n`. -/
theorem dyckPathOf_congr {n : ℕ} {μ ν : ℕ → ℕ} (h : ∀ i ≤ n, μ i = ν i) :
    dyckPathOf n μ = dyckPathOf n ν := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dyckPathOf_succ, dyckPathOf_succ, ih fun i hi => h i (by omega), h n (by omega),
      h (n + 1) le_rfl]

/-- The word of a sequence on `n` steps has exactly `n` down steps. -/
theorem count_D_dyckPathOf (n : ℕ) (μ : ℕ → ℕ) : (dyckPathOf n μ).count DyckStep.D = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dyckPathOf_succ, ih, List.count_replicate]

/-- If `μ 0 = 0` and `μ` is weakly increasing up to `n`, the word on `n` steps has `μ n` up
steps. -/
theorem count_U_dyckPathOf {n : ℕ} {μ : ℕ → ℕ} (h0 : μ 0 = 0)
    (hmono : ∀ i < n, μ i ≤ μ (i + 1)) : (dyckPathOf n μ).count DyckStep.U = μ n := by
  induction n with
  | zero => simp [dyckPathOf_zero, h0]
  | succ n ih =>
    have := hmono n (by omega)
    simp only [dyckPathOf_succ, List.count_append, ih fun i hi => hmono i (by omega),
      List.count_replicate_self, not_false_eq_true, ne_eq, reduceCtorEq, List.count_cons_of_ne,
      List.count_nil, add_zero]
    omega

/-- For `i ≤ n`, the word on `i` steps is a prefix of the word on `n` steps. -/
theorem dyckPathOf_prefix {i n : ℕ} (h : i ≤ n) (μ : ℕ → ℕ) :
    dyckPathOf i μ <+: dyckPathOf n μ := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact List.prefix_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (ih (by omega)).trans (by rw [dyckPathOf_succ]; exact List.prefix_append _ _)
    · exact List.prefix_refl _

/-- If `0 = μ₀ ≤ μ₁ ≤ ⋯ ≤ μₙ` with `μᵢ ≥ i`, every prefix of the word has at most as many down
steps as up steps. -/
theorem count_D_take_dyckPathOf_le {n : ℕ} {μ : ℕ → ℕ} (h0 : μ 0 = 0)
    (hmono : ∀ i < n, μ i ≤ μ (i + 1)) (hle : ∀ i ≤ n, i ≤ μ i) (k : ℕ) :
    ((dyckPathOf n μ).take k).count DyckStep.D ≤ ((dyckPathOf n μ).take k).count DyckStep.U := by
  induction n generalizing k with
  | zero => simp [dyckPathOf_zero]
  | succ n ih =>
    have hm := hmono n (by omega)
    have hn := hle n (by omega)
    have hn1 := hle (n + 1) le_rfl
    rw [dyckPathOf_succ, List.take_append]
    simp only [List.count_append]
    rcases le_or_gt k (dyckPathOf n μ).length with hk | hk
    · have := ih (fun i hi => hmono i (by omega)) (fun i hi => hle i (by omega)) k
      simp [Nat.sub_eq_zero_of_le hk, this]
    · rw [List.take_of_length_le hk.le, count_U_dyckPathOf h0 fun i hi => hmono i (by omega),
        count_D_dyckPathOf, List.take_append, List.take_replicate]
      simp only [List.count_append, List.count_replicate, List.length_replicate]
      rcases le_or_gt (k - (dyckPathOf n μ).length) (μ (n + 1) - μ n) with hk' | hk'
      · simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.sub_eq_zero_of_le hk',
          List.take_zero, List.count_nil, add_zero, BEq.rfl, min_eq_left hk',
          ge_iff_le]
        omega
      · have : k - (dyckPathOf n μ).length - (μ (n + 1) - μ n) ≠ 0 := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero this
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, hj, Nat.succ_eq_add_one,
          List.take_succ_cons, List.take_nil, List.nodup_cons, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_self, List.mem_cons, or_false,
          List.count_eq_one_of_mem, zero_add, BEq.rfl, min_eq_right hk'.le, ne_eq,
          List.count_cons_of_ne, List.count_nil, add_zero, Order.add_one_le_iff, gt_iff_lt]
        omega

/-- The word of a sequence `0 = μ₀ ≤ μ₁ ≤ ⋯ ≤ μₙ = n` with `μᵢ ≥ i` is a Dyck word of
semilength `n`. -/
theorem exists_dyckWord_dyckPathOf {n : ℕ} {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) :
    ∃ p : DyckWord, (p : List DyckStep) = dyckPathOf n μ ∧ p.semilength = n := by
  obtain ⟨h0, hmono, hle, hn⟩ := hμ
  have hU := count_U_dyckPathOf h0 hmono
  refine ⟨⟨dyckPathOf n μ, by rw [hU, count_D_dyckPathOf, hn],
    count_D_take_dyckPathOf_le h0 hmono hle⟩, rfl, ?_⟩
  simp [DyckWord.semilength, hU, hn]

/-- The words `U^a D l` and `U^b D l'` are equal only when `a = b` and `l = l'`. -/
theorem replicate_U_append_D_inj {a b : ℕ} {l l' : List DyckStep}
    (h : List.replicate a DyckStep.U ++ DyckStep.D :: l =
      List.replicate b DyckStep.U ++ DyckStep.D :: l') :
    a = b ∧ l = l' := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact (ih h).imp_left (congrArg _)

/-- The word of a weakly increasing sequence determines the sequence. -/
theorem eq_of_dyckPathOf_eq {n : ℕ} {μ ν : ℕ → ℕ} (h0 : μ 0 = ν 0)
    (hμ : ∀ i < n, μ i ≤ μ (i + 1)) (hν : ∀ i < n, ν i ≤ ν (i + 1))
    (h : dyckPathOf n μ = dyckPathOf n ν) : ∀ i ≤ n, μ i = ν i := by
  induction n generalizing μ ν with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h0
  | succ n ih =>
    rw [dyckPathOf_succ', dyckPathOf_succ'] at h
    simp only [List.append_assoc, List.singleton_append] at h
    obtain ⟨h1, h2⟩ := replicate_U_append_D_inj h
    have hμ0 : μ 0 ≤ μ 1 := hμ 0 (by omega)
    have hν0 : ν 0 ≤ ν 1 := hν 0 (by omega)
    have := ih (μ := fun i => μ (i + 1)) (ν := fun i => ν (i + 1)) (by change μ 1 = ν 1; omega)
      (fun i hi => hμ (i + 1) (by omega)) (fun i hi => hν (i + 1) (by omega)) h2
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact this i (by omega)

/-- Every word in `U, D` is the word of a weakly increasing sequence followed by `U`s. -/
theorem exists_eq_dyckPathOf_append (l : List DyckStep) :
    ∃ (μ : ℕ → ℕ) (e : ℕ), μ 0 = 0 ∧ (∀ i < l.count DyckStep.D, μ i ≤ μ (i + 1)) ∧
      l = dyckPathOf (l.count DyckStep.D) μ ++ List.replicate e DyckStep.U := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => 0, 0, rfl, by simp, rfl⟩
  | append_singleton l x ih =>
    obtain ⟨μ, e, h0, hmono, hl⟩ := ih
    cases x with
    | U =>
      have hc : (l ++ [DyckStep.U]).count DyckStep.D = l.count DyckStep.D := by simp
      refine ⟨μ, e + 1, h0, by simpa [hc] using hmono, ?_⟩
      rw [hc]
      conv_lhs => rw [hl]
      simp [List.replicate_succ']
    | D =>
      set c := l.count DyckStep.D
      have hc : (l ++ [DyckStep.D]).count DyckStep.D = c + 1 := by simp [c]
      rw [hc]
      refine ⟨fun k => if k ≤ c then μ k else μ c + e, 0, by simp [h0], ?_, ?_⟩
      · intro i hi
        by_cases hic : i + 1 ≤ c
        · simp [show i ≤ c by omega, hic, hmono i (by omega)]
        · simp [show i = c by omega]
      · rw [dyckPathOf_succ, dyckPathOf_congr (ν := μ) (fun i hi => by simp [hi])]
        conv_lhs => rw [hl]
        simp

/-- Every Dyck word of semilength `n` is the word of a sequence `0 = μ₀ ≤ ⋯ ≤ μₙ = n` with
`μᵢ ≥ i`. -/
theorem exists_isDyckHeightSeq {n : ℕ} (p : DyckWord) (hp : p.semilength = n) :
    ∃ μ, IsDyckHeightSeq n μ ∧ (p : List DyckStep) = dyckPathOf n μ := by
  obtain ⟨μ, e, h0, hmono, hl⟩ := exists_eq_dyckPathOf_append (p : List DyckStep)
  have hD : (p : List DyckStep).count DyckStep.D = n := by
    rw [← p.count_U_eq_count_D]; exact hp
  rw [hD] at hmono hl
  have hle : ∀ i ≤ n, i ≤ μ i := by
    intro i hi
    obtain ⟨t, ht⟩ := dyckPathOf_prefix hi μ
    have htake : (p : List DyckStep).take (dyckPathOf i μ).length = dyckPathOf i μ := by
      rw [hl, ← ht, List.append_assoc, List.take_left]
    have := p.count_D_le_count_U (dyckPathOf i μ).length
    rwa [htake, count_D_dyckPathOf, count_U_dyckPathOf h0 (fun j hj => hmono j (by omega))]
      at this
  have hU : (p : List DyckStep).count DyckStep.U = n := hp
  rw [hl, List.count_append, count_U_dyckPathOf h0 hmono, List.count_replicate_self] at hU
  have hn := hle n le_rfl
  obtain rfl : e = 0 := by omega
  exact ⟨μ, ⟨h0, hmono, hle, by omega⟩, by simpa using hl⟩

/-! ### Prefix maxima of a permutation -/

/-- `prefixMax w i = 1 + max(w₀, …, w_{i-1})` (and `0` for `i = 0`): the book's `mᵢ(w)` with
`1`-based values. -/
def prefixMax (w : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  (univ.filter fun j : Fin n => j.val < i).sup fun j => (w j).val + 1

/-- The lattice path `L_w` of a permutation, as a word in the Dyck steps `U` (east) and `D`
(south): with `m_i = max(w₁, …, w_i)` and `m₀ = 0` (values `1`-based), it is
`U^(m₁ - m₀) D U^(m₂ - m₁) D ⋯ U^(m_n - m_{n-1}) D`. -/
@[enumerative_combinatorics "def_1_5_p48_lattice_path_perm"]
def latticePath (w : Equiv.Perm (Fin n)) : List DyckStep :=
  dyckPathOf n (prefixMax w)

/-- The lattice path `L_w` is the word of the prefix maxima of `w`. -/
theorem latticePath_eq_dyckPathOf (w : Equiv.Perm (Fin n)) :
    latticePath w = dyckPathOf n (prefixMax w) := rfl

/-- The prefix maximum over the empty prefix is `0`. -/
theorem prefixMax_zero (w : Equiv.Perm (Fin n)) : prefixMax w 0 = 0 := by
  simp [prefixMax]

/-- The prefix maximum over the first `j + 1` entries is the larger of the prefix maximum over the
first `j` entries and `w j + 1`. -/
theorem prefixMax_succ (w : Equiv.Perm (Fin n)) (j : Fin n) :
    prefixMax w (j.val + 1) = max (prefixMax w j.val) ((w j).val + 1) := by
  have : (univ.filter fun i : Fin n => i.val < j.val + 1) =
      insert j (univ.filter fun i : Fin n => i.val < j.val) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    rw [Fin.ext_iff]; omega
  rw [prefixMax, this, sup_insert, prefixMax, max_comm]

/-- The prefix maxima of a permutation are weakly increasing. -/
theorem prefixMax_mono (w : Equiv.Perm (Fin n)) {i i' : ℕ} (h : i ≤ i') :
    prefixMax w i ≤ prefixMax w i' :=
  Finset.sup_mono (fun j => by simp only [mem_filter, mem_univ, true_and]; omega)

/-- For `i ≤ n`, the maximum of the first `i` entries of a permutation is at least `i`. -/
theorem le_prefixMax (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≤ n) : i ≤ prefixMax w i := by
  calc i = (univ.filter fun j : Fin n => j.val < i).card :=
        (Fin.card_filter_val_lt.trans (min_eq_right hi)).symm
    _ ≤ (range (prefixMax w i)).card := by
        refine Finset.card_le_card_of_injOn (fun j => (w j).val) (fun j hj => ?_) ?_
        · exact Finset.mem_coe.2 (mem_range.2 (Finset.le_sup (f := fun j => (w j).val + 1) hj))
        · intro a _ b _ hab
          exact w.injective (Fin.ext hab)
    _ = prefixMax w i := card_range _

/-- The prefix maxima of a permutation of `[n]` are at most `n`. -/
theorem prefixMax_le (w : Equiv.Perm (Fin n)) (i : ℕ) : prefixMax w i ≤ n :=
  Finset.sup_le fun j _ => (w j).isLt

/-- The prefix maxima of a permutation of `[n]` satisfy `0 = m₀ ≤ m₁ ≤ ⋯ ≤ mₙ = n` with
`mᵢ ≥ i`. -/
theorem isDyckHeightSeq_prefixMax (w : Equiv.Perm (Fin n)) :
    IsDyckHeightSeq n (prefixMax w) :=
  ⟨prefixMax_zero w, fun i _ => prefixMax_mono w (by omega), fun i hi => le_prefixMax w hi,
    le_antisymm (prefixMax_le w n) (le_prefixMax w le_rfl)⟩

/-- At a jump of the prefix maxima, the entry is a left-to-right maximum. -/
theorem lt_of_prefixMax_lt (w : Equiv.Perm (Fin n)) {j : Fin n}
    (h : prefixMax w j.val < prefixMax w (j.val + 1)) :
    (w j).val + 1 = prefixMax w (j.val + 1) ∧ ∀ i < j, w i < w j := by
  rw [prefixMax_succ] at h ⊢
  have hlt : prefixMax w j.val < (w j).val + 1 := (lt_max_iff.1 h).resolve_left (lt_irrefl _)
  refine ⟨(max_eq_right hlt.le).symm, fun i hi => ?_⟩
  have : (w i).val + 1 ≤ prefixMax w j.val :=
    Finset.le_sup (f := fun j => (w j).val + 1) (by simpa using hi)
  exact Fin.lt_def.2 (by omega)

/-- Away from the jumps of the prefix maxima, some earlier entry is larger. -/
theorem exists_lt_of_prefixMax_le (w : Equiv.Perm (Fin n)) {j : Fin n}
    (h : prefixMax w (j.val + 1) ≤ prefixMax w j.val) : ∃ i < j, w j < w i := by
  rw [prefixMax_succ] at h
  have hle : (w j).val + 1 ≤ prefixMax w j.val := le_of_max_le_right h
  obtain ⟨i, hi, hji⟩ := (Finset.le_sup_iff (by simp)).1 hle
  simp only [mem_filter, mem_univ, true_and] at hi
  have hij : i < j := hi
  refine ⟨i, hij, lt_of_le_of_ne (Fin.le_def.2 (by omega)) fun heq => hij.ne ?_⟩
  exact (w.injective heq).symm

/-- The lattice path of every permutation of `[n]` is a Dyck word of semilength `n`. -/
@[enumerative_combinatorics "lem_1_5_p49_lattice_path_dyck"]
theorem exists_dyckWord_latticePath (w : Equiv.Perm (Fin n)) :
    ∃ p : DyckWord, (p : List DyckStep) = latticePath w ∧ p.semilength = n :=
  exists_dyckWord_dyckPathOf (isDyckHeightSeq_prefixMax w)

/-- A word has a decreasing subsequence of length three exactly when there are positions
`i < j < k` with `w i > w j > w k`. -/
theorem hasDecreasingSubseq_three_iff (w : Fin n → α) :
    HasDecreasingSubseq w 3 ↔ ∃ i j k, i < j ∧ j < k ∧ w j < w i ∧ w k < w j := by
  constructor
  · rintro ⟨f, hf, hw⟩
    exact ⟨f 0, f 1, f 2, hf 0 1 (by decide), hf 1 2 (by decide), hw 0 1 (by decide),
      hw 1 2 (by decide)⟩
  · rintro ⟨i, j, k, hij, hjk, h1, h2⟩
    refine ⟨![i, j, k], fun a b hab => ?_, fun a b hab => ?_⟩
    · fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact hij | exact hjk | exact hij.trans hjk
    · fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact h1 | exact h2 | exact h2.trans h1

/-! ### Injectivity of `w ↦ L_w` on `321`-free permutations -/

/-- In a `321`-free permutation, an entry that is not a left-to-right maximum is smaller than
every later entry. -/
theorem lt_of_prefixMax_le {w : Equiv.Perm (Fin n)} (hw : ¬ HasDecreasingSubseq ⇑w 3)
    {i j : Fin n} (hij : i < j) (hi : prefixMax w (i.val + 1) ≤ prefixMax w i.val) :
    w i < w j := by
  by_contra hji
  have hji : w j < w i :=
    lt_of_le_of_ne (not_lt.1 hji) fun heq => hij.ne (w.injective heq).symm
  obtain ⟨k, hki, hik⟩ := exists_lt_of_prefixMax_le w hi
  exact hw ((hasDecreasingSubseq_three_iff _).2 ⟨k, i, j, hki, hij, hik, hji⟩)

/-- If `w` is `321`-free, `v` and `w` have the same prefix maxima, and they agree before position
`j`, then `v j` is not less than `w j`. -/
theorem not_lt_of_prefixMax_eq (v w : Equiv.Perm (Fin n)) (hw : ¬ HasDecreasingSubseq ⇑w 3)
    (h : ∀ i ≤ n, prefixMax v i = prefixMax w i) (j : Fin n) (hlt : ∀ i < j, v i = w i) :
    ¬ v j < w j := by
  intro hvj
  have hk : w (w.symm (v j)) = v j := w.apply_symm_apply _
  rcases lt_trichotomy (w.symm (v j)) j with hkj | hkj | hjk
  · have := hlt _ hkj
    rw [hk] at this
    exact hkj.ne (v.injective this)
  · rw [hkj] at hk
    exact hvj.ne hk.symm
  · have h1 := h j.val j.isLt.le
    have h2 := h (j.val + 1) j.isLt
    by_cases hjump : prefixMax w j.val < prefixMax w (j.val + 1)
    · have hv := (lt_of_prefixMax_lt v (by rwa [h1, h2])).1
      have hw' := (lt_of_prefixMax_lt w hjump).1
      exact hvj.ne (Fin.ext (by omega))
    · have := lt_of_prefixMax_le hw hjk (not_lt.1 hjump)
      rw [hk] at this
      exact lt_asymm hvj this

/-- A permutation with no decreasing subsequence of length three is determined by its prefix
maxima. -/
theorem eq_of_prefixMax_eq {v w : Equiv.Perm (Fin n)} (hv : ¬ HasDecreasingSubseq ⇑v 3)
    (hw : ¬ HasDecreasingSubseq ⇑w 3) (h : ∀ i ≤ n, prefixMax v i = prefixMax w i) :
    v = w := by
  refine Equiv.ext fun j => ?_
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases lt_trichotomy (v j) (w j) with h1 | h1 | h1
    · exact absurd h1 (not_lt_of_prefixMax_eq v w hw h j ih)
    · exact h1
    · exact absurd h1 (not_lt_of_prefixMax_eq w v hv (fun i hi => (h i hi).symm) j
        (fun i hi => (ih i hi).symm))

/-! ### The `321`-free permutation with given prefix maxima -/

/-- A sequence `0 = μ₀ ≤ μ₁ ≤ ⋯ ≤ μₙ = n` is weakly increasing on `[0, n]`. -/
theorem IsDyckHeightSeq.mono {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) {i i' : ℕ} (h : i ≤ i')
    (hi' : i' ≤ n) : μ i ≤ μ i' := by
  obtain ⟨-, hmono, -, -⟩ := hμ
  induction i' with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ i' ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (ih (by omega) (by omega)).trans (hmono i' (by omega))
    · exact le_rfl

/-- The terms `μ i` with `i ≤ n` of a sequence `0 = μ₀ ≤ μ₁ ≤ ⋯ ≤ μₙ = n` are at most `n`. -/
theorem IsDyckHeightSeq.apply_le {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) {i : ℕ} (hi : i ≤ n) :
    μ i ≤ n :=
  (hμ.mono hi le_rfl).trans_eq hμ.2.2.2

/-- The terms of a sequence `0 = μ₀ ≤ μ₁ ≤ ⋯ ≤ μₙ = n` with `μᵢ ≥ i` satisfy `i ≤ μ i` for
`i ≤ n`. -/
theorem IsDyckHeightSeq.le_apply {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) {i : ℕ} (hi : i ≤ n) :
    i ≤ μ i :=
  hμ.2.2.1 i hi

/-- The positions `j` (`0`-based) where the sequence `μ` jumps: `μ j < μ (j + 1)`. -/
def jumps (n : ℕ) (μ : ℕ → ℕ) : Finset (Fin n) :=
  univ.filter fun j : Fin n => μ j.val < μ (j.val + 1)

/-- The value `μ (j + 1) - 1` (reduced mod `n` to land in `Fin n`). -/
def jumpValue (μ : ℕ → ℕ) (j : Fin n) : Fin n :=
  ⟨(μ (j.val + 1) - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- The value of `jumpValue μ j` is `μ (j + 1) - 1`. -/
theorem jumpValue_val {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) (j : Fin n) :
    (jumpValue μ j).val = μ (j.val + 1) - 1 := by
  have h1 := hμ.apply_le (i := j.val + 1) j.isLt
  have h2 := hμ.le_apply (i := j.val + 1) j.isLt
  exact Nat.mod_eq_of_lt (by omega)

/-- `jumpValue μ j + 1 = μ (j + 1)`. -/
theorem jumpValue_val_add_one {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) (j : Fin n) :
    (jumpValue μ j).val + 1 = μ (j.val + 1) := by
  have h2 := hμ.le_apply (i := j.val + 1) j.isLt
  rw [jumpValue_val hμ]; omega

/-- If `i < j` and `j` is a jump of `μ`, then `μ (i + 1) < μ (j + 1)`. -/
theorem lt_of_mem_jumps {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) {i j : Fin n} (hij : i < j)
    (hj : j ∈ jumps n μ) : μ (i.val + 1) < μ (j.val + 1) := by
  simp only [jumps, mem_filter, mem_univ, true_and] at hj
  exact (hμ.mono (show i.val + 1 ≤ j.val from hij) j.isLt.le).trans_lt hj

/-- `jumpValue μ` is injective on the jumps of `μ`. -/
theorem injOn_jumpValue {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) :
    Set.InjOn (jumpValue μ) (jumps n μ : Set (Fin n)) := by
  intro i hi j hj hij
  have h := congrArg Fin.val hij
  rw [jumpValue_val hμ, jumpValue_val hμ] at h
  have := hμ.le_apply (i := i.val + 1) i.isLt
  have := hμ.le_apply (i := j.val + 1) j.isLt
  rcases lt_trichotomy i j with h' | h' | h'
  · have := lt_of_mem_jumps hμ h' hj; omega
  · exact h'
  · have := lt_of_mem_jumps hμ h' hi; omega

/-- The values `μ (j + 1) - 1` taken at the jumps `j` of `μ`. -/
def jumpValues (n : ℕ) (μ : ℕ → ℕ) : Finset (Fin n) := (jumps n μ).image (jumpValue μ)

/-- There are as many jump values of `μ` as jumps of `μ`. -/
theorem card_jumpValues {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) :
    (jumpValues n μ).card = (jumps n μ).card :=
  card_image_of_injOn (injOn_jumpValue hμ)

/-- The increasing bijection from the non-jump positions onto the values not taken at jumps. -/
def nonJumpIso {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) :
    ↥(jumps n μ)ᶜ ≃o ↥(jumpValues n μ)ᶜ :=
  ((jumps n μ)ᶜ.orderIsoOfFin rfl).symm.trans
    ((jumpValues n μ)ᶜ.orderIsoOfFin (by rw [card_compl, card_compl, card_jumpValues hμ]))

/-- The book's inverse of `w ↦ L_w`: the value `μ (j + 1) - 1` at each jump `j` of `μ`, and the
remaining values in increasing order at the remaining positions. -/
def permOfHeightsFun {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) (j : Fin n) : Fin n :=
  if h : j ∈ jumps n μ then jumpValue μ j else (nonJumpIso hμ ⟨j, mem_compl.2 h⟩).val

/-- The function `permOfHeightsFun hμ` is injective. -/
theorem permOfHeightsFun_injective {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) :
    Function.Injective (permOfHeightsFun hμ) := by
  intro i j hij
  unfold permOfHeightsFun at hij
  by_cases hi : i ∈ jumps n μ <;> by_cases hj : j ∈ jumps n μ <;>
    simp only [hi, hj, dite_true, dite_false] at hij
  · exact injOn_jumpValue hμ hi hj hij
  · have := (nonJumpIso hμ ⟨j, mem_compl.2 hj⟩).prop
    rw [← hij, mem_compl] at this
    exact absurd (mem_image_of_mem _ hi) this
  · have := (nonJumpIso hμ ⟨i, mem_compl.2 hi⟩).prop
    rw [hij, mem_compl] at this
    exact absurd (mem_image_of_mem _ hj) this
  · exact congrArg Subtype.val ((nonJumpIso hμ).injective (Subtype.ext hij))

/-- If an order isomorphism `e : N ≃o W` of finite sets is such that `W` has at least as many
elements in a down-closed set `P` as `N` has elements `≤ j`, then `e j ∈ P`. -/
theorem orderIso_mem_of_card_filter_le {β : Type*} [LinearOrder β] {N W : Finset β}
    (e : N ≃o W) (j : N) (P : β → Prop) [DecidablePred P] (hP : ∀ x y, x ≤ y → P y → P x)
    (h : (N.filter (· ≤ j.val)).card ≤ (W.filter P).card) : P (e j).val := by
  by_contra hn
  let g : β → β := fun x => if hx : x ∈ W then (e.symm ⟨x, hx⟩).val else x
  have h1 : (W.filter P).card ≤ (N.filter (· < j.val)).card := by
    refine Finset.card_le_card_of_injOn g (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · simp only [coe_filter, Set.mem_ofPred_eq] at hx
      simp only [g, hx.1, dite_true, coe_filter, Set.mem_ofPred_eq]
      refine ⟨(e.symm ⟨x, hx.1⟩).prop, ?_⟩
      by_contra hle
      have : e j ≤ ⟨x, hx.1⟩ := by
        rw [← e.apply_symm_apply ⟨x, hx.1⟩]
        exact e.monotone (not_lt.1 hle)
      exact hn (hP _ _ this hx.2)
    · simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only [g, hx.1, hy.1, dite_true] at hxy
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext hxy))
  have h2 : (N.filter (· < j.val)).card < (N.filter (· ≤ j.val)).card := by
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.le⟩
    · have := hsub (mem_filter.2 ⟨j.prop, le_rfl⟩)
      simp at this
  omega

/-- For `j ∉ R`, the elements of `Rᶜ` that are `≤ j` and those of `R` that are `< j` together
number `j + 1`. -/
theorem card_compl_filter_le_add_card_filter_lt {R : Finset (Fin n)} {j : Fin n} (hj : j ∉ R) :
    (Rᶜ.filter (· ≤ j)).card + (R.filter (· < j)).card = j.val + 1 := by
  have hsub : R.filter (· < j) ⊆ univ.filter fun x : Fin n => x.val < j.val + 1 := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact Nat.lt_succ_of_lt hx.2
  have heq : Rᶜ.filter (· ≤ j) = (univ.filter fun x : Fin n => x.val < j.val + 1) \
      R.filter (· < j) := by
    ext x
    simp only [mem_filter, mem_compl, mem_sdiff, mem_univ, true_and, not_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.lt_succ_of_le h2, fun hx => absurd hx h1⟩
    · rintro ⟨h1, h2⟩
      have hxj : x ≤ j := Nat.le_of_lt_succ h1
      refine ⟨fun hx => h2 hx (lt_of_le_of_ne hxj fun e => hj (e ▸ hx)), hxj⟩
  rw [heq, card_sdiff_add_card_eq_card hsub, Fin.card_filter_val_lt, min_eq_right j.isLt]

/-- The elements of `Vᶜ` and of `V` below `m ≤ n` together number `m`. -/
theorem card_compl_filter_val_lt_add_card_filter_val_lt (V : Finset (Fin n)) {m : ℕ}
    (hm : m ≤ n) :
    (Vᶜ.filter fun x : Fin n => x.val < m).card + (V.filter fun x : Fin n => x.val < m).card =
      m := by
  have heq : (Vᶜ.filter fun x : Fin n => x.val < m) =
      (univ.filter fun x : Fin n => x.val < m) \
        (V.filter fun x : Fin n => x.val < m) := by
    ext x
    simp only [mem_filter, mem_compl, mem_sdiff, mem_univ, true_and, not_and]
    tauto
  rw [heq, card_sdiff_add_card_eq_card
    (fun x hx => by simp only [mem_filter] at hx ⊢; simp [hx.2]), Fin.card_filter_val_lt,
    min_eq_right hm]

/-- At a non-jump position `j`, the constructed entry is below `μ j` (the book's claim
`w_j < μ_j`). -/
theorem permOfHeightsFun_lt {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) {j : Fin n}
    (hj : j ∉ jumps n μ) : (permOfHeightsFun hμ j).val < μ j.val := by
  rw [permOfHeightsFun, dif_neg hj]
  have hj' : ¬ μ j.val < μ (j.val + 1) := by simpa [jumps] using hj
  have hjj : μ (j.val + 1) = μ j.val := by
    have := hμ.mono (i' := j.val + 1) (Nat.le_succ j.val) j.isLt; omega
  have hμj : j.val + 1 ≤ μ j.val := hjj ▸ hμ.le_apply (i := j.val + 1) j.isLt
  have hμn : μ j.val ≤ n := hμ.apply_le j.isLt.le
  refine orderIso_mem_of_card_filter_le (nonJumpIso hμ) ⟨j, mem_compl.2 hj⟩
    (fun x : Fin n => x.val < μ j.val) (fun x y hxy hy => lt_of_le_of_lt hxy hy) ?_
  simp only
  set R := jumps n μ
  set V := jumpValues n μ
  have hN : (Rᶜ.filter (· ≤ j)).card + (R.filter (· < j)).card = j.val + 1 :=
    card_compl_filter_le_add_card_filter_lt hj
  have hW : (Vᶜ.filter fun x : Fin n => x.val < μ j.val).card +
      (V.filter fun x : Fin n => x.val < μ j.val).card = μ j.val :=
    card_compl_filter_val_lt_add_card_filter_val_lt V hμn
  have hV : (V.filter fun x : Fin n => x.val < μ j.val).card ≤ (R.filter (· < j)).card := by
    refine (card_le_card fun x hx => ?_).trans (card_image_le (f := jumpValue μ))
    simp only [mem_filter, V, jumpValues, mem_image] at hx
    obtain ⟨⟨i, hi, rfl⟩, hx⟩ := hx
    refine mem_image.2 ⟨i, mem_filter.2 ⟨hi, ?_⟩, rfl⟩
    by_contra hij
    have hji : j < i := lt_of_le_of_ne (not_lt.1 hij) fun e => hj (e ▸ hi)
    have := lt_of_mem_jumps hμ hji hi
    have := jumpValue_val_add_one hμ i
    omega
  omega

/-- The permutation with prefix maxima `μ` whose entries that are not left-to-right maxima
increase. -/
noncomputable def permOfHeights {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (permOfHeightsFun_injective hμ))

/-- The permutation `permOfHeights hμ` sends `j` to `permOfHeightsFun hμ j`. -/
theorem permOfHeights_apply {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) (j : Fin n) :
    permOfHeights hμ j = permOfHeightsFun hμ j := rfl

/-- The prefix maxima of `permOfHeights hμ` are `μ`. -/
theorem prefixMax_permOfHeights {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) :
    ∀ i ≤ n, prefixMax (permOfHeights hμ) i = μ i := by
  intro i hi
  induction i with
  | zero =>
    obtain ⟨h0, -, -, -⟩ := hμ
    rw [prefixMax_zero, h0]
  | succ i ih =>
    have h := prefixMax_succ (permOfHeights hμ) ⟨i, hi⟩
    simp only at h
    rw [h, ih (by omega), permOfHeights_apply]
    have hstep := hμ.mono (i' := i + 1) (Nat.le_succ i) hi
    by_cases hj : (⟨i, hi⟩ : Fin n) ∈ jumps n μ
    · have hlt : μ i < μ (i + 1) := by simpa [jumps] using hj
      rw [permOfHeightsFun, dif_pos hj, jumpValue_val_add_one hμ]
      exact max_eq_right hlt.le
    · have hlt : ¬ μ i < μ (i + 1) := by simpa [jumps] using hj
      have := permOfHeightsFun_lt hμ hj
      simp only at this
      rw [max_eq_left (by omega)]
      omega

/-- A position `j` is a jump of `μ` exactly when the prefix maxima of `permOfHeights hμ` jump
at `j`. -/
theorem mem_jumps_iff_prefixMax {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) (j : Fin n) :
    j ∈ jumps n μ ↔
      prefixMax (permOfHeights hμ) j.val < prefixMax (permOfHeights hμ) (j.val + 1) := by
  rw [prefixMax_permOfHeights hμ _ j.isLt.le, prefixMax_permOfHeights hμ _ j.isLt]
  simp [jumps]

/-- The permutation `permOfHeights hμ` has no decreasing subsequence of length three. -/
theorem not_hasDecreasingSubseq_permOfHeights {μ : ℕ → ℕ} (hμ : IsDyckHeightSeq n μ) :
    ¬ HasDecreasingSubseq ⇑(permOfHeights hμ) 3 := by
  rw [hasDecreasingSubseq_three_iff]
  rintro ⟨i, j, k, hij, hjk, h1, h2⟩
  by_cases hjR : j ∈ jumps n μ
  · exact lt_asymm h1 ((lt_of_prefixMax_lt _ ((mem_jumps_iff_prefixMax hμ j).1 hjR)).2 i hij)
  by_cases hkR : k ∈ jumps n μ
  · exact lt_asymm (h2.trans h1)
      ((lt_of_prefixMax_lt _ ((mem_jumps_iff_prefixMax hμ k).1 hkR)).2 i (hij.trans hjk))
  have := (nonJumpIso hμ).strictMono
    (show (⟨j, mem_compl.2 hjR⟩ : ↥(jumps n μ)ᶜ) < ⟨k, mem_compl.2 hkR⟩ from hjk)
  rw [permOfHeights_apply, permOfHeights_apply, permOfHeightsFun, permOfHeightsFun,
    dif_neg hjR, dif_neg hkR] at h2
  exact lt_asymm h2 this

/-- `w ↦ L_w` is a bijection from the permutations of `[n]` with no decreasing subsequence of
length three onto the Dyck words of semilength `n`. -/
@[enumerative_combinatorics "lem_1_5_p49_lattice_path_bij"]
theorem bijOn_latticePath :
    Set.BijOn (latticePath (n := n)) {w | ¬ HasDecreasingSubseq ⇑w 3}
      {l | ∃ p : DyckWord, (p : List DyckStep) = l ∧ p.semilength = n} := by
  refine ⟨fun w _ => exists_dyckWord_latticePath w, fun v hv w hw h => ?_,
    fun l ⟨p, hpl, hp⟩ => ?_⟩
  · rw [latticePath_eq_dyckPathOf, latticePath_eq_dyckPathOf] at h
    obtain ⟨-, hvm, -, -⟩ := isDyckHeightSeq_prefixMax v
    obtain ⟨-, hwm, -, -⟩ := isDyckHeightSeq_prefixMax w
    exact eq_of_prefixMax_eq hv hw
      (eq_of_dyckPathOf_eq (by rw [prefixMax_zero, prefixMax_zero]) hvm hwm h)
  · obtain ⟨μ, hμ, hpμ⟩ := exists_isDyckHeightSeq p hp
    refine ⟨permOfHeights hμ, not_hasDecreasingSubseq_permOfHeights hμ, ?_⟩
    rw [latticePath_eq_dyckPathOf, dyckPathOf_congr (prefixMax_permOfHeights hμ), ← hpμ, hpl]

/-- Equation (1.52): the number of permutations of `[n]` with no decreasing subsequence of
length three is the Catalan number `C_n`. -/
@[enumerative_combinatorics "lem_1_5_p49_321_catalan"]
theorem card_noDecreasingSubseq_three (n : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => ¬ HasDecreasingSubseq ⇑w 3).card = catalan n := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan]
  have hb := bijOn_latticePath (n := n)
  calc (univ.filter fun w : Equiv.Perm (Fin n) => ¬ HasDecreasingSubseq ⇑w 3).card
      = Set.ncard {w : Equiv.Perm (Fin n) | ¬ HasDecreasingSubseq ⇑w 3} := by
        rw [← Set.ncard_coe_finset, coe_filter]; simp
    _ = Set.ncard {l | ∃ p : DyckWord, (p : List DyckStep) = l ∧ p.semilength = n} := by
        rw [← hb.image_eq, hb.injOn.ncard_image]
    _ = Set.ncard ((fun p : DyckWord => (p : List DyckStep)) '' {p | p.semilength = n}) := by
        congr 1; ext l; simp [and_comm]
    _ = Set.ncard {p : DyckWord | p.semilength = n} :=
        Set.ncard_image_of_injective _ fun a b h => DyckWord.ext h
    _ = Fintype.card {p : DyckWord // p.semilength = n} := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]; rfl

/-- A word is `321`-avoiding exactly when it has no decreasing subsequence of length three. -/
@[enumerative_combinatorics "lem_1_5_p50_avoid_321_iff"]
theorem avoids_321_iff (w : Fin n → α) :
    Avoids w (Equiv.swap (0 : Fin 3) 2) ↔ ¬ HasDecreasingSubseq w 3 := by
  have hu : ∀ a b : Fin 3, (Equiv.swap (0 : Fin 3) 2 a < Equiv.swap (0 : Fin 3) 2 b ↔ b < a) := by
    decide
  unfold Avoids HasDecreasingSubseq
  refine not_congr ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, fun a b hab => (h b a).2 ((hu b a).2 hab)⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, fun a b => ?_⟩⟩
  rw [hu]
  refine ⟨fun hlt => ?_, fun hba => h b a hba⟩
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd hlt (lt_asymm (h a b hab))
  · exact absurd hlt (lt_irrefl _)
  · exact hab

/-- A word avoids `132` exactly when it has no positions `a < b < c` with
`w a < w c < w b`. -/
theorem avoids_132_iff_forall (w : Fin n → α) :
    Avoids w (Equiv.swap (1 : Fin 3) 2) ↔
      ∀ a b c : Fin n, a < b → b < c → w a < w c → ¬ w c < w b := by
  unfold Avoids
  constructor
  · intro h a b c hab hbc h1 h2
    refine h ⟨![a, b, c], ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [hab.trans hbc]
    · intro x y
      fin_cases x <;> fin_cases y <;>
        simp [Equiv.swap_apply_def, h1, h2, h1.trans h2, (h1.trans h2).not_gt, h1.not_gt, h2.not_gt]
  · rintro h ⟨f, hf, hu⟩
    exact h (f 0) (f 1) (f 2) (hf 0 1 (by decide)) (hf 1 2 (by decide)) ((hu 0 2).2 (by decide))
      ((hu 2 1).2 (by decide))

/-- A down-closed subset of `Fin n` is the set of indices below its cardinality. -/
theorem mem_iff_val_lt_card_of_downClosed {S : Finset (Fin n)}
    (hS : ∀ j ∈ S, ∀ j', j' ≤ j → j' ∈ S) (j : Fin n) : j ∈ S ↔ j.val < S.card := by
  constructor
  · intro hj
    have := card_le_card (show Iic j ⊆ S from fun j' hj' => hS j hj j' (mem_Iic.1 hj'))
    rw [Fin.card_Iic] at this
    omega
  · intro hj
    by_contra hc
    have := card_le_card (show S ⊆ Iio j from fun j' hj' =>
      mem_Iio.2 (lt_of_not_ge fun hle => hc (hS j' hj' j hle)))
    rw [Fin.card_Iio] at this
    omega

/-- If the diagram of `w` is the Ferrers diagram of `l`, then row `i` of the diagram has `l i`
cells. -/
theorem card_row_eq_of_rotheDiagram_eq {w : Equiv.Perm (Fin n)} {l : Fin n → ℕ}
    (h : rotheDiagram w = univ.filter fun p => p.2.val < l p.1) (i : Fin n) :
    ((rotheDiagram w).filter fun p => p.1 = i).card = l i := by
  have hle : l i ≤ (w i).val := by
    by_contra hc
    have : (i, w i) ∈ rotheDiagram w := by
      rw [h]
      simp only [mem_filter, mem_univ, true_and]
      omega
    simp [rotheDiagram] at this
  have : ((rotheDiagram w).filter fun p => p.1 = i) =
      (univ.filter fun j : Fin n => j.val < l i).map
        ⟨fun j => (i, j), fun a b hab => by simpa using hab⟩ := by
    rw [h]
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨hb, rfl⟩
      exact ⟨b, hb, rfl⟩
    · rintro ⟨c, hc, hce⟩
      change (i, c) = (a, b) at hce
      simp only [Prod.mk.injEq] at hce
      obtain ⟨rfl, rfl⟩ := hce
      exact ⟨hc, rfl⟩
  rw [this, card_map, Fin.card_filter_val_lt]
  have := (w i).isLt
  omega

/-- Row `i` of the diagram has at most `n - 1 - i` cells. -/
theorem card_row_rotheDiagram_add_le (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ((rotheDiagram w).filter fun p => p.1 = i).card + i.val + 1 ≤ n := by
  have : ((rotheDiagram w).filter fun p => p.1 = i).card ≤ (Ioi i).card := by
    apply card_le_card_of_injOn (fun p => w.symm p.2)
    · intro p hp
      simp only [rotheDiagram, mem_filter, mem_univ, true_and, coe_filter, Set.mem_ofPred_eq]
        at hp
      simp only [coe_Ioi, Set.mem_Ioi]
      exact hp.2 ▸ hp.1.2
    · intro p hp q hq hpq
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) (w.symm.injective hpq)
  rw [Fin.card_Ioi] at this
  omega

/-- For a `132`-avoiding permutation, the cells of row `i` of the diagram form a down-closed
set of columns. -/
theorem downClosed_filter_of_avoids_132 {w : Equiv.Perm (Fin n)}
    (h : ∀ a b c : Fin n, a < b → b < c → w a < w c → ¬ w c < w b) (i : Fin n) :
    ∀ j ∈ univ.filter (fun j => j < w i ∧ i < w.symm j), ∀ j', j' ≤ j →
      j' ∈ univ.filter (fun j => j < w i ∧ i < w.symm j) := by
  intro j hj j' hj'
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj'.lt_or_eq with hlt | rfl
  · refine ⟨hlt.trans hj.1, ?_⟩
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hlt' | heq
    · exact h (w.symm j') i (w.symm j) hlt' hj.2 (by simpa using hlt) (by simpa using hj.1)
    · have : j' = w i := by rw [← heq]; simp
      exact absurd (this ▸ hlt.trans hj.1) (lt_irrefl _)
  · exact hj

/-- For a `132`-avoiding permutation, the rows of the diagram shrink as the row index grows. -/
theorem filter_subset_filter_of_avoids_132 {w : Equiv.Perm (Fin n)}
    (h : ∀ a b c : Fin n, a < b → b < c → w a < w c → ¬ w c < w b) {i i' : Fin n}
    (hii' : i ≤ i') : univ.filter (fun j => j < w i' ∧ i' < w.symm j) ⊆
      univ.filter (fun j => j < w i ∧ i < w.symm j) := by
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  refine ⟨?_, lt_of_le_of_lt hii' hj.2⟩
  rcases hii'.lt_or_eq with hlt | rfl
  · by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hlt' | heq
    · exact h i i' (w.symm j) hlt hj.2 (by simpa using hlt') (by simpa using hj.1)
    · have : w.symm j = i := by rw [← heq]; simp
      exact absurd (this ▸ hj.2) (not_lt.2 hlt.le)
  · exact hj.1

/-- A permutation is `132`-avoiding exactly when its diagram is the Ferrers diagram
`{(i, j) : j ≤ λᵢ}` of a weakly decreasing sequence `λ`. -/
@[enumerative_combinatorics "lem_1_5_p50_132_diagram"]
theorem avoids_132_iff_rotheDiagram (w : Equiv.Perm (Fin n)) :
    Avoids ⇑w (Equiv.swap (1 : Fin 3) 2) ↔
      ∃ l : Fin n → ℕ, Antitone l ∧ rotheDiagram w = univ.filter fun p => p.2.val < l p.1 := by
  rw [avoids_132_iff_forall]
  constructor
  · intro h
    refine ⟨fun i => (univ.filter fun j => j < w i ∧ i < w.symm j).card,
      fun i i' hii' => card_le_card (filter_subset_filter_of_avoids_132 h hii'), ?_⟩
    ext ⟨i, j⟩
    rw [mem_filter, ← mem_iff_val_lt_card_of_downClosed (downClosed_filter_of_avoids_132 h i)]
    simp [rotheDiagram]
  · rintro ⟨l, hl, hD⟩ a b c hab hbc h1 h2
    have hb : (b, w c) ∈ rotheDiagram w := by simp [rotheDiagram, h2, hbc]
    rw [hD] at hb
    have ha : (a, w c) ∈ rotheDiagram w := by
      rw [hD]
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      exact lt_of_lt_of_le hb (hl hab.le)
    simp only [rotheDiagram, mem_filter, mem_univ, true_and] at ha
    exact absurd h1 (not_lt.2 ha.1.le)

/-- If the diagram of a permutation is the Ferrers diagram of `λ`, then `λᵢ ≤ n - i`. -/
@[enumerative_combinatorics "lem_1_5_p50_132_shape_bound"]
theorem le_of_rotheDiagram_eq (w : Equiv.Perm (Fin n)) (l : Fin n → ℕ)
    (h : rotheDiagram w = univ.filter fun p => p.2.val < l p.1) (i : Fin n) :
    l i + i.val + 1 ≤ n := by
  have := card_row_rotheDiagram_add_le w i
  rwa [card_row_eq_of_rotheDiagram_eq h] at this

/-- A permutation whose code `i ↦ #{k > i : w k < w i}` is weakly decreasing avoids `132`. -/
theorem avoids_132_of_antitone_code (w : Equiv.Perm (Fin n))
    (hw : Antitone fun i => (univ.filter fun k : Fin n => i < k ∧ w k < w i).card) :
    Avoids ⇑w (Equiv.swap (1 : Fin 3) 2) := by
  rw [avoids_132_iff_forall]
  intro a b c hab hbc h1 h2
  have hA : (univ.filter fun x : Fin n => x < b ∧ w x < w c).Nonempty := ⟨a, by simp [hab, h1]⟩
  set a' := (univ.filter fun x : Fin n => x < b ∧ w x < w c).max' hA
  have ha' : a' < b ∧ w a' < w c := (mem_filter.1 (max'_mem _ hA)).2
  set T := univ.filter fun k : Fin n => b < k ∧ w k < w a'
  have h1' : (univ.filter fun k : Fin n => a' < k ∧ w k < w a') ⊆ T := by
    intro k hk
    simp only [T, mem_filter, mem_univ, true_and] at hk ⊢
    refine ⟨?_, hk.2⟩
    by_contra hkb
    rcases (not_lt.1 hkb).lt_or_eq with hlt | rfl
    · have : k ≤ a' := le_max' _ k (by simp [hlt, hk.2.trans ha'.2])
      exact absurd hk.1 (not_lt.2 this)
    · exact absurd (hk.2.trans (ha'.2.trans h2)) (lt_irrefl _)
  have h2' : insert c T ⊆ univ.filter fun k : Fin n => b < k ∧ w k < w b := by
    intro k hk
    simp only [T, mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk
    · exact ⟨hbc, h2⟩
    · exact ⟨hk.1, hk.2.trans (ha'.2.trans h2)⟩
  have hc : c ∉ T := by simp [T, (ha'.2).le.not_gt]
  have h3 := card_le_card h2'
  rw [card_insert_of_notMem hc] at h3
  have h4 := card_le_card h1'
  have h5 := hw ha'.1.le
  simp only at h5
  omega

/-- Every sequence `λ₁ ≥ ⋯ ≥ λₙ ≥ 0` with `λᵢ ≤ n - i` has a Ferrers diagram that is the diagram
of a permutation. -/
@[enumerative_combinatorics "lem_1_5_p50_132_shape_exists"]
theorem exists_rotheDiagram_eq {l : Fin n → ℕ} (hl : l ∈ staircaseSeqs n) :
    ∃ w : Equiv.Perm (Fin n), rotheDiagram w = univ.filter fun p => p.2.val < l p.1 := by
  simp only [staircaseSeqs, mem_filter] at hl
  obtain ⟨v, -, hv⟩ := (bijOn_inversionTable n).surjOn
    (show l ∈ (inversionTables n : Set (Fin n → ℕ)) by simpa [inversionTables] using hl.1)
  have hcode : ∀ i, (univ.filter fun k : Fin n => i < k ∧ v⁻¹ k < v⁻¹ i).card = l i := by
    intro i
    rw [← permCode_apply, permCode, inv_inv, hv]
  have hav : Avoids ⇑v⁻¹ (Equiv.swap (1 : Fin 3) 2) :=
    avoids_132_of_antitone_code _ fun i j hij => by simpa only [hcode] using hl.2 i j hij
  obtain ⟨l', -, hD⟩ := (avoids_132_iff_rotheDiagram _).1 hav
  have : l' = l := funext fun i => by
    rw [← card_row_eq_of_rotheDiagram_eq hD i, card_rotheDiagram_row, hcode]
  exact ⟨v⁻¹, this ▸ hD⟩

/-- The row counts of the diagram give a bijection from the `132`-avoiding permutations of `[n]`
onto the sequences `λ₁ ≥ ⋯ ≥ λₙ ≥ 0` with `λᵢ ≤ n - i`. -/
@[enumerative_combinatorics "lem_1_5_p50_132_bij"]
theorem bijOn_rotheDiagram_rows :
    Set.BijOn
      (fun w : Equiv.Perm (Fin n) => fun i => ((rotheDiagram w).filter fun p => p.1 = i).card)
      {w | Avoids ⇑w (Equiv.swap (1 : Fin 3) 2)} (staircaseSeqs n : Set (Fin n → ℕ)) := by
  refine ⟨fun w hw => ?_, fun v hv w hw hvw => ?_, fun l hl => ?_⟩
  · obtain ⟨l, hl, hD⟩ := (avoids_132_iff_rotheDiagram w).1 hw
    have : (fun i => ((rotheDiagram w).filter fun p => p.1 = i).card) = l :=
      funext (card_row_eq_of_rotheDiagram_eq hD)
    beta_reduce
    rw [this]
    simp only [staircaseSeqs, coe_filter, Fintype.mem_piFinset, mem_range, Set.mem_ofPred_eq]
    exact ⟨fun i => by have := le_of_rotheDiagram_eq w l hD i; omega, fun i j hij => hl hij⟩
  · obtain ⟨l, -, hD⟩ := (avoids_132_iff_rotheDiagram v).1 hv
    obtain ⟨l', -, hD'⟩ := (avoids_132_iff_rotheDiagram w).1 hw
    have h1 := funext (card_row_eq_of_rotheDiagram_eq hD)
    have h2 := funext (card_row_eq_of_rotheDiagram_eq hD')
    apply rotheDiagram_injective
    rw [hD, hD', ← h1, ← h2]
    exact congrArg (fun l : Fin n → ℕ => univ.filter fun p : Fin n × Fin n => p.2.val < l p.1) hvw
  · obtain ⟨w, hD⟩ := exists_rotheDiagram_eq hl
    simp only [staircaseSeqs, coe_filter, Set.mem_ofPred_eq] at hl
    exact ⟨w, (avoids_132_iff_rotheDiagram w).2 ⟨l, fun i j hij => hl.2 i j hij, hD⟩,
      funext (card_row_eq_of_rotheDiagram_eq hD)⟩

/-- A sequence `l` lies in `staircaseSeqs n` exactly when `l i < n - i` for all `i` and `l` is
weakly decreasing. -/
theorem mem_staircaseSeqs {l : Fin n → ℕ} :
    l ∈ staircaseSeqs n ↔ (∀ i : Fin n, l i < n - i.val) ∧ Antitone l := by
  simp [staircaseSeqs, Antitone]

/-- The sequences `l ∈ Λ_{n+1}` whose first index `j` with `l j = n - j` (the first return of
the corresponding Dyck path) is `k`. -/
def staircaseFiber (n : ℕ) (k : Fin (n + 1)) : Finset (Fin (n + 1) → ℕ) :=
  (staircaseSeqs (n + 1)).filter
    fun l => l k = n - k.val ∧ ∀ j : Fin (n + 1), j < k → l j < n - j.val

/-- Every sequence of `staircaseSeqs (n + 1)` lies in the fiber of its first return. -/
theorem staircaseSeqs_succ_eq_biUnion (n : ℕ) :
    staircaseSeqs (n + 1) = univ.biUnion (staircaseFiber n) := by
  ext l
  simp only [mem_biUnion, mem_univ, true_and, staircaseFiber, mem_filter]
  constructor
  · intro hl
    have hb := (mem_staircaseSeqs.1 hl).1
    have hP : (univ.filter fun k : Fin (n + 1) => l k = n - k.val).Nonempty :=
      ⟨Fin.last n, by have := hb (Fin.last n); simp at this ⊢; omega⟩
    refine ⟨_, hl, (mem_filter.1 (min'_mem _ hP)).2, fun j hj => ?_⟩
    have h1 := hb j
    have h2 : l j ≠ n - j.val := fun h => absurd (min'_le _ j (by simp [h])) (not_le.2 hj)
    omega
  · rintro ⟨k, hl, -⟩
    exact hl

/-- The fibers `staircaseFiber n k` for distinct `k` are disjoint. -/
theorem pairwiseDisjoint_staircaseFiber (n : ℕ) :
    ((univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint (staircaseFiber n) := by
  intro k _ k' _ hkk'
  rw [Function.onFun, disjoint_left]
  intro l hl hl'
  simp only [staircaseFiber, mem_filter] at hl hl'
  rcases lt_or_gt_of_ne hkk' with h | h
  · have := hl'.2.2 k h
    omega
  · have := hl.2.2 k' h
    omega

/-- Cutting `l : Fin (n + 1) → ℕ` at `k` into the shifted part before `k` and the part after. -/
def staircaseSplit (n : ℕ) (k : Fin (n + 1)) (l : Fin (n + 1) → ℕ) :
    (Fin k → ℕ) × (Fin (n - k) → ℕ) :=
  (fun j => l ⟨j, by have := k.isLt; omega⟩ - (n - k),
    fun t => l ⟨k + 1 + t, by have := k.isLt; omega⟩)

/-- Gluing `a` (shifted up by `n - k`), the value `n - k`, and `b` into one sequence. -/
def staircaseJoin (n : ℕ) (k : Fin (n + 1)) (ab : (Fin k → ℕ) × (Fin (n - k) → ℕ)) :
    Fin (n + 1) → ℕ := fun j =>
  if h : j.val < k then ab.1 ⟨j, h⟩ + (n - k)
  else if h' : j.val = k then n - k
  else ab.2 ⟨j - k - 1, by have := j.isLt; omega⟩

/-- Cutting a sequence of `staircaseFiber n k` at `k` gives a pair in `Λ_k × Λ_{n-k}`. -/
theorem staircaseSplit_mem {n : ℕ} {k : Fin (n + 1)} {l : Fin (n + 1) → ℕ}
    (hl : l ∈ staircaseFiber n k) :
    staircaseSplit n k l ∈ staircaseSeqs k ×ˢ staircaseSeqs (n - k) := by
  have hk := k.isLt
  simp only [staircaseFiber, mem_filter, mem_staircaseSeqs] at hl
  obtain ⟨⟨hb, ha⟩, hk', hlt⟩ := hl
  simp only [staircaseSplit, mem_product, mem_staircaseSeqs]
  refine ⟨⟨fun j => ?_, fun i j hij => ?_⟩, ⟨fun t => ?_, fun i j hij => ?_⟩⟩
  · have := hlt ⟨j, by omega⟩ (Fin.mk_lt_of_lt_val j.isLt)
    dsimp only at this ⊢
    omega
  · exact Nat.sub_le_sub_right (ha (Fin.mk_le_mk.2 (Fin.le_def.1 hij))) _
  · have := hb ⟨k + 1 + t, by omega⟩
    dsimp only at this ⊢
    omega
  · exact ha (Fin.mk_le_mk.2 (Nat.add_le_add_left (Fin.le_def.1 hij) _))

/-- Gluing a pair in `Λ_k × Λ_{n-k}` gives a sequence of `staircaseFiber n k`. -/
theorem staircaseJoin_mem {n : ℕ} {k : Fin (n + 1)} {ab : (Fin k → ℕ) × (Fin (n - k) → ℕ)}
    (hab : ab ∈ staircaseSeqs k ×ˢ staircaseSeqs (n - k)) :
    staircaseJoin n k ab ∈ staircaseFiber n k := by
  have hk := k.isLt
  obtain ⟨a, b⟩ := ab
  simp only [mem_product, mem_staircaseSeqs] at hab
  obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := hab
  simp only [staircaseJoin, staircaseFiber, mem_filter, mem_staircaseSeqs]
  refine ⟨⟨fun j => ?_, fun i j hij => ?_⟩, by simp, fun j hj => ?_⟩
  · split_ifs with h1 h2
    · have := ha ⟨j, h1⟩
      dsimp only at this
      omega
    · omega
    · have := hb ⟨j - k - 1, by omega⟩
      dsimp only at this
      omega
  · rw [Fin.le_def] at hij
    dsimp only [staircaseJoin]
    split_ifs with h1 h2 h3 h4 h3 h4 h5 h6 <;> try omega
    · exact Nat.add_le_add_right (ha' (Fin.mk_le_mk.2 hij)) _
    · have := hb ⟨j - k - 1, by omega⟩
      dsimp only at this
      omega
    · have := hb ⟨j - k - 1, by omega⟩
      dsimp only at this
      omega
    · exact hb' (Fin.mk_le_mk.2 (by omega))
  · rw [Fin.lt_def] at hj
    simp only [hj, dite_true]
    have := ha ⟨j, hj⟩
    dsimp only at this
    omega

/-- Cutting `l` at its first return `k` splits the fiber into `Λ_k × Λ_{n-k}`. -/
theorem card_staircaseFiber (n : ℕ) (k : Fin (n + 1)) :
    (staircaseFiber n k).card = (staircaseSeqs k).card * (staircaseSeqs (n - k)).card := by
  rw [← card_product]
  have hk := k.isLt
  refine card_nbij' (staircaseSplit n k) (staircaseJoin n k)
    (fun _ => staircaseSplit_mem) (fun _ => staircaseJoin_mem) ?_ ?_
  · intro l (hl : l ∈ staircaseFiber n k)
    simp only [staircaseFiber, mem_filter, mem_staircaseSeqs] at hl
    obtain ⟨⟨hb, ha⟩, hk', hlt⟩ := hl
    funext j
    dsimp only [staircaseJoin, staircaseSplit]
    split_ifs with h1 h2
    · have : l k ≤ l j := ha (Fin.le_def.2 (by omega))
      simp only [Fin.eta]
      omega
    · rw [← hk']
      congr 1
      ext
      simp [h2]
    · congr 1
      ext
      simp only
      omega
  · rintro ⟨a, b⟩ -
    simp only [staircaseSplit, staircaseJoin, Prod.mk.injEq]
    refine ⟨funext fun j => ?_, funext fun t => ?_⟩
    · simp [j.isLt]
    · have h1 : ¬ (k.val + 1 + t.val < k.val) := by omega
      have h2 : k.val + 1 + t.val ≠ k.val := by omega
      simp only [h1, h2, dite_false]
      congr 1
      ext
      simp only
      omega

/-- The first-return recurrence `#Λ_{n+1} = ∑_k #Λ_k · #Λ_{n-k}`. -/
theorem card_staircaseSeqs_succ (n : ℕ) :
    (staircaseSeqs (n + 1)).card =
      ∑ k : Fin (n + 1), (staircaseSeqs k).card * (staircaseSeqs (n - k)).card := by
  rw [staircaseSeqs_succ_eq_biUnion, card_biUnion (pairwiseDisjoint_staircaseFiber n)]
  exact sum_congr rfl fun k _ => card_staircaseFiber n k

/-- There are `C_n` sequences `λ₁ ≥ ⋯ ≥ λₙ ≥ 0` with `λᵢ ≤ n - i`. -/
@[enumerative_combinatorics "lem_1_5_p50_staircase_catalan"]
theorem card_staircaseSeqs (n : ℕ) : (staircaseSeqs n).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [staircaseSeqs]
    · rw [card_staircaseSeqs_succ, catalan_succ]
      refine sum_congr rfl fun k _ => ?_
      rw [ih k (by omega), ih (n - k) (by omega)]

/-- A word `w` avoids `u` exactly when its reverse avoids the reverse of `u`. -/
theorem avoids_comp_rev_iff (w : Fin n → α) {k : ℕ} (u : Equiv.Perm (Fin k)) :
    Avoids (fun i => w (Fin.rev i)) (Fin.revPerm.trans u) ↔ Avoids w u := by
  unfold Avoids
  refine not_congr
    ⟨fun ⟨f, hf, h⟩ => ⟨fun a => Fin.rev (f (Fin.rev a)), fun a b hab => ?_, fun a b => ?_⟩,
      fun ⟨f, hf, h⟩ => ⟨fun a => Fin.rev (f (Fin.rev a)), fun a b hab => ?_, fun a b => ?_⟩⟩
  · exact Fin.rev_lt_rev.2 (hf _ _ (Fin.rev_lt_rev.2 hab))
  · simpa using h (Fin.rev a) (Fin.rev b)
  · exact Fin.rev_lt_rev.2 (hf _ _ (Fin.rev_lt_rev.2 hab))
  · simpa using h (Fin.rev a) (Fin.rev b)

/-- Reversing the pattern `u = u₁ ⋯ u_k` to `u_k ⋯ u₁` does not change the number of avoiders. -/
@[enumerative_combinatorics "lem_1_5_p50_avoid_reverse"]
theorem card_avoids_reverse {k : ℕ} (u : Equiv.Perm (Fin k)) :
    (univ.filter fun w : Equiv.Perm (Fin n) => Avoids ⇑w (Fin.revPerm.trans u)).card =
      (univ.filter fun w : Equiv.Perm (Fin n) => Avoids ⇑w u).card := by
  refine Finset.card_nbij' Fin.revPerm.trans Fin.revPerm.trans
    (fun w hw => ?_) (fun w hw => ?_) (fun w _ => ?_) (fun w _ => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact (avoids_comp_rev_iff (fun i => w (Fin.rev i)) u).1 (by simpa using hw)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact (avoids_comp_rev_iff w u).2 hw
  · ext i; simp
  · ext i; simp

/-- A word `w` avoids `u` exactly when its complement avoids the complement of `u`. -/
theorem avoids_rev_comp_iff {m : ℕ} (w : Fin n → Fin m) {k : ℕ} (u : Equiv.Perm (Fin k)) :
    Avoids (fun i => Fin.rev (w i)) (u.trans Fin.revPerm) ↔ Avoids w u := by
  unfold Avoids
  refine not_congr ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, fun a b => ?_⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, fun a b => ?_⟩⟩
  · simpa using h b a
  · simpa using h b a

/-- Complementing the pattern `u` to `(k + 1 - u₁) ⋯ (k + 1 - u_k)` does not change the number of
avoiders. -/
@[enumerative_combinatorics "lem_1_5_p50_avoid_complement"]
theorem card_avoids_complement {k : ℕ} (u : Equiv.Perm (Fin k)) :
    (univ.filter fun w : Equiv.Perm (Fin n) => Avoids ⇑w (u.trans Fin.revPerm)).card =
      (univ.filter fun w : Equiv.Perm (Fin n) => Avoids ⇑w u).card := by
  refine Finset.card_nbij' (fun w => w.trans Fin.revPerm) (fun w => w.trans Fin.revPerm)
    (fun w hw => ?_) (fun w hw => ?_) (fun w _ => ?_) (fun w _ => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact (avoids_rev_comp_iff (fun i => Fin.rev (w i)) u).1 (by simpa using hw)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    exact (avoids_rev_comp_iff w u).2 hw
  · ext i; simp
  · ext i; simp

/-- `#S₁₃₂(n) = C_n`. -/
theorem card_avoids_132 (n : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => Avoids ⇑w (Equiv.swap (1 : Fin 3) 2)).card =
      catalan n := by
  have h := bijOn_rotheDiagram_rows (n := n)
  rw [← card_staircaseSeqs n]
  exact card_nbij _ (fun w hw => h.mapsTo (by simpa using hw))
    (fun v hv w hw => h.injOn (by simpa using hv) (by simpa using hw))
    (fun l hl => by obtain ⟨w, hw, rfl⟩ := h.surjOn hl; exact ⟨w, by simpa using hw, rfl⟩)

/-- For every pattern `u ∈ S₃`, the number of `u`-avoiding permutations of `[n]` is the Catalan
number `C_n`; in particular `#S₁₃₂(n) = C_n`. -/
@[enumerative_combinatorics "lem_1_5_p50_132_catalan"]
theorem card_avoids_of_three (u : Equiv.Perm (Fin 3)) (n : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => Avoids ⇑w u).card = catalan n := by
  have h132 := card_avoids_132 n
  have h321 : (univ.filter fun w : Equiv.Perm (Fin n) =>
      Avoids ⇑w (Equiv.swap (0 : Fin 3) 2)).card = catalan n := by
    rw [← card_noDecreasingSubseq_three n]
    simp only [avoids_321_iff]
  have hu : u = Equiv.swap 1 2 ∨ u = Fin.revPerm.trans (Equiv.swap 1 2) ∨
      u = (Equiv.swap 1 2).trans Fin.revPerm ∨
      u = Fin.revPerm.trans ((Equiv.swap 1 2).trans Fin.revPerm) ∨
      u = Equiv.swap 0 2 ∨ u = Fin.revPerm.trans (Equiv.swap 0 2) := by
    revert u
    decide
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h132
  · rw [card_avoids_reverse, h132]
  · rw [card_avoids_complement, h132]
  · rw [card_avoids_reverse, card_avoids_complement, h132]
  · exact h321
  · rw [card_avoids_reverse, h321]

/-- Proposition 1.5.1: `∑_{w ∈ S₁₃₂(n)} q ^ inv(w) = ∑_λ q ^ |λ|`, the sum over the sequences
`λ₁ ≥ ⋯ ≥ λₙ ≥ 0` with `λᵢ ≤ n - i`. -/
@[enumerative_combinatorics "prop_1_5_1"]
theorem sum_avoids_132_X_pow_numInversions (n : ℕ) :
    ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Avoids ⇑w (Equiv.swap (1 : Fin 3) 2)),
        (Polynomial.X : Polynomial ℕ) ^ numInversions ⇑w =
      ∑ l ∈ staircaseSeqs n, Polynomial.X ^ ∑ i, l i := by
  have h := bijOn_rotheDiagram_rows (n := n)
  refine sum_nbij _ (fun w hw => h.mapsTo (by simpa using hw))
    (fun v hv w hw => h.injOn (by simpa using hv) (by simpa using hw))
    (fun l hl => by obtain ⟨w, hw, rfl⟩ := h.surjOn hl; exact ⟨w, by simpa using hw, rfl⟩)
    fun w _ => ?_
  rw [← card_rotheDiagram,
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_univ _]

end EnumerativeCombinatorics
