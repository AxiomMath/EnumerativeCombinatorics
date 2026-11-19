/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.DescentSet
public import EnumerativeCombinatorics.Permutation.MajorIndex
public import EnumerativeCombinatorics.Partition.QBinomial
public import EnumerativeCombinatorics.Poset.RankExamples

/-!
# Block words of permutations and chains of subsets

For `S = {a₀ < a₁ < ⋯ < a_{k-1}} ⊆ [n - 1]` (listed by `S.orderEmbOfFin`), cut the `0`-based
positions `0, …, n - 1` of a word before each `a_j`. The block of position `i` is
`blockIndex n S i ∈ [0, k]`.

* A permutation `w` with `D(w) ⊆ S` is increasing on each block, and the word
  `x ↦ blockIndex n S (w⁻¹ x)` has the same number of inversions as `w`.
* A word `g : [n] → [0, k]` with `#{x | g x ≤ j} = a_j` for `j < k` corresponds to the chain
  `{x | g x ≤ 0} ⊆ ⋯ ⊆ {x | g x ≤ k - 1}` of subsets of `[n]` with sizes `S`, and every chain of
  subsets whose set of sizes is `S` arises exactly once.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section InvDescent

/-- For a predicate `P` on `Fin k` closed downwards, `#{i | P i} ≤ j` iff `¬ P j`. -/
theorem card_filter_le_iff_of_le_imp {k : ℕ} {P : Fin k → Prop} [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P j → P i) (j : Fin k) : #{i | P i} ≤ j.val ↔ ¬ P j := by
  constructor
  · intro h hj
    have hsub : Iic j ⊆ ({i | P i} : Finset (Fin k)) := fun i hi =>
      mem_filter.mpr ⟨mem_univ _, hP i j (mem_Iic.mp hi) hj⟩
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hj
    refine (card_le_card fun i hi => ?_).trans_eq (Fin.card_Iio j)
    simp only [mem_filter, mem_univ, true_and] at hi
    exact mem_Iio.mpr (lt_of_not_ge fun hji => hj (hP j i hji hi))

/-- The letter counts of a word in `Fin (k + 1)` are the differences of its cumulative counts. -/
theorem card_filter_eq_card_filter_le_sub {m k : ℕ} (g : Fin m → Fin (k + 1)) (a : Fin (k + 1)) :
    #{x | g x = a} =
      #{x | (g x).val ≤ a.val} - if a.val = 0 then 0 else #{x | (g x).val ≤ a.val - 1} := by
  have h : #{x | (g x).val ≤ a.val} =
      #{x | g x = a} + #{x | (g x).val ≤ a.val - 1 ∧ a.val ≠ 0} := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun x _ h1 h2 => by
      rw [h1] at h2
      omega), ← filter_or]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  split_ifs with ha
  · have h0 : (univ.filter fun x => (g x).val ≤ a.val - 1 ∧ a.val ≠ 0) = ∅ :=
      filter_false_of_mem fun x _ h => h.2 ha
    rw [h0, card_empty] at h
    omega
  · simp only [ne_eq, ha, not_false_eq_true, and_true] at h
    omega

/-! ### The block index of a position -/

/-- The block of the `0`-based position `i` when `[n]` is cut before each element of `S`: the
number of elements of `S` that are at most `i`. -/
def blockIndex (n : ℕ) (S : Finset ℕ) (i : Fin n) : Fin (#S + 1) :=
  ⟨#{j : Fin #S | S.orderEmbOfFin rfl j ≤ i.val},
    Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))⟩

variable {n : ℕ} {S : Finset ℕ}

/-- Position `i` lies in a block of index at most `j` iff `i < a_j`. -/
theorem blockIndex_le_iff (i : Fin n) (j : Fin #S) :
    (blockIndex n S i).val ≤ j.val ↔ i.val < S.orderEmbOfFin rfl j := by
  rw [blockIndex, card_filter_le_iff_of_le_imp fun a b hab h =>
    ((S.orderEmbOfFin rfl).monotone hab).trans h]
  exact not_le

/-- The block index is monotone in the position. -/
theorem monotone_blockIndex : Monotone (blockIndex n S) := fun i i' h => by
  rw [Fin.le_def]
  simp only [blockIndex]
  exact card_le_card fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact hj.trans (Fin.le_def.mp h)

/-- Adjacent positions `i` and `j = i + 1` lie in one block iff `j ∉ S`. -/
theorem blockIndex_eq_blockIndex_iff {i j : Fin n} (hij : j.val = i.val + 1) :
    (blockIndex n S i).val = (blockIndex n S j).val ↔ j.val ∉ S := by
  have hsub : (univ.filter fun a : Fin #S => S.orderEmbOfFin rfl a ≤ i.val) ⊆
      univ.filter fun a : Fin #S => S.orderEmbOfFin rfl a ≤ j.val := fun a ha => by
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    omega
  constructor
  · intro h hjS
    obtain ⟨a, ha⟩ : j.val ∈ Set.range (S.orderEmbOfFin rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => by
      have : a ∈ univ.filter fun a : Fin #S => S.orderEmbOfFin rfl a ≤ j.val := by simp [ha]
      rw [← he] at this
      simp only [mem_filter, mem_univ, true_and] at this
      omega⟩)
    simp only [blockIndex] at h
    omega
  · intro hjS
    simp only [blockIndex]
    congr 1
    refine filter_congr fun a _ => ⟨fun h => by omega, fun h => ?_⟩
    have hne : S.orderEmbOfFin rfl a ≠ j.val := fun he =>
      hjS (he ▸ orderEmbOfFin_mem S rfl a)
    omega

/-- `D(w) ⊆ S` iff `w` increases across adjacent positions of each block. -/
theorem descentSet_subset_iff_blockIndex (w : Equiv.Perm (Fin n)) :
    descentSet ⇑w ⊆ S ↔ ∀ i j : Fin n, j.val = i.val + 1 →
      (blockIndex n S i).val = (blockIndex n S j).val → w i < w j := by
  constructor
  · intro h i j hij hb
    by_contra hlt
    have hne : w j ≠ w i := w.injective.ne fun h' => by
      subst h'
      omega
    have hmem : i.val + 1 ∈ descentSet ⇑w :=
      mem_image.mpr ⟨i, by simpa using ⟨j, hij, lt_of_le_of_ne (not_lt.mp hlt) hne⟩, rfl⟩
    exact (blockIndex_eq_blockIndex_iff hij).mp hb (hij ▸ h hmem)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hij, hwj⟩ := by simpa using hi
    by_contra hS
    exact lt_asymm hwj (h i j hij ((blockIndex_eq_blockIndex_iff hij).mpr (hij ▸ hS)))

/-- `blockEnd` and `blockIndex` cut `[n]` into the same blocks: adjacent positions `i` and
`j = i + 1` lie in one block of the one iff they lie in one block of the other. -/
theorem blockEnd_eq_blockEnd_iff_blockIndex_eq {i j : Fin n} (hij : j.val = i.val + 1) :
    blockEnd n S i = blockEnd n S j ↔ (blockIndex n S i).val = (blockIndex n S j).val :=
  (blockEnd_eq_blockEnd_iff hij).trans (blockIndex_eq_blockIndex_iff hij).symm

/-- For `w` increasing on the blocks, the word recording the block of each value has the
inversions of `w`. -/
theorem numInversions_blockIndex_comp_symm {w : Equiv.Perm (Fin n)}
    (hw : ∀ i j : Fin n, j.val = i.val + 1 →
      (blockIndex n S i).val = (blockIndex n S j).val → w i < w j) :
    numInversions (fun x => blockIndex n S (w.symm x)) = numInversions ⇑w := by
  unfold numInversions
  refine card_nbij' (fun p => (w.symm p.2, w.symm p.1)) (fun p => (w p.2, w p.1)) ?_ ?_
    (fun _ _ => by simp) (fun _ _ => by simp)
  · rintro ⟨x, y⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      Equiv.apply_symm_apply] at h ⊢
    exact ⟨lt_of_not_ge fun hle => h.2.not_ge (monotone_blockIndex hle), h.1⟩
  · rintro ⟨i, j⟩ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply] at h ⊢
    refine ⟨h.2, lt_of_le_of_ne (monotone_blockIndex h.1.le) fun he => ?_⟩
    exact lt_asymm (lt_of_block_adjacent_lt (b := fun i => (blockIndex n S i).val)
      (fun _ _ h => monotone_blockIndex h) hw h.1 (congrArg Fin.val he)) h.2

/-- The positions in the blocks `0, …, j` are the first `a_j` positions. -/
theorem card_filter_blockIndex_le (hS : S ⊆ Icc 1 (n - 1)) (j : Fin #S) :
    #{i : Fin n | (blockIndex n S i).val ≤ j.val} = S.orderEmbOfFin rfl j := by
  simp_rw [blockIndex_le_iff]
  have hlt : S.orderEmbOfFin rfl j < n := by
    have := mem_Icc.mp (hS (orderEmbOfFin_mem S rfl j))
    omega
  rw [Fin.card_filter_val_lt]
  omega

/-! ### Block words of permutations -/

/-- The words `g` whose cumulative counts `#{x | g x ≤ j}` are the elements of `S`. -/
def blockWords (n : ℕ) (S : Finset ℕ) : Finset (Fin n → Fin (#S + 1)) :=
  univ.filter fun g => ∀ j : Fin #S, #{x | (g x).val ≤ j.val} = S.orderEmbOfFin rfl j

/-- Two words in `Fin (k + 1)` with the same cumulative counts have the same letter counts. -/
theorem card_filter_val_eq_of_card_filter_le_eq {m k : ℕ} {g g' : Fin m → Fin (k + 1)}
    (h : ∀ j : Fin k, #{x | (g x).val ≤ j.val} = #{x | (g' x).val ≤ j.val}) (t : ℕ) :
    #{x | (g x).val = t} = #{x | (g' x).val = t} := by
  have hcum (s : ℕ) (hs : s ≤ k) : #{x | (g x).val ≤ s} = #{x | (g' x).val ≤ s} := by
    rcases hs.lt_or_eq with hs | rfl
    · exact h ⟨s, hs⟩
    · rw [filter_true_of_mem fun x _ => Nat.lt_succ_iff.mp (g x).isLt,
        filter_true_of_mem fun x _ => Nat.lt_succ_iff.mp (g' x).isLt]
  by_cases ht : t < k + 1
  · have hval (f : Fin m → Fin (k + 1)) :
        #{x | (f x).val = t} = #{x | f x = ⟨t, ht⟩} := by
      congr 1
      exact filter_congr fun x _ => by simp [Fin.ext_iff]
    rw [hval, hval, card_filter_eq_card_filter_le_sub, card_filter_eq_card_filter_le_sub]
    simp only
    rw [hcum t (by omega)]
    split_ifs
    · rfl
    · rw [hcum (t - 1) (by omega)]
  · rw [filter_false_of_mem fun x _ (h : (g x).val = t) => ht (h ▸ (g x).isLt),
      filter_false_of_mem fun x _ (h : (g' x).val = t) => ht (h ▸ (g' x).isLt)]

/-- The word of block indices of the positions lies in `blockWords n S`. -/
theorem blockIndex_mem_blockWords (hS : S ⊆ Icc 1 (n - 1)) : blockIndex n S ∈ blockWords n S :=
  mem_filter.mpr ⟨mem_univ _, card_filter_blockIndex_le hS⟩

/-- Recording the block of each value is a bijection from the permutations `w` with
`D(w) ⊆ S` onto `blockWords n S`, and it preserves the number of inversions. -/
theorem sum_filter_descentSet_subset_eq_sum_blockWords {M : Type*} [AddCommMonoid M]
    (hS : S ⊆ Icc 1 (n - 1)) (φ : ℕ → M) :
    ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => descentSet ⇑w ⊆ S), φ (numInversions ⇑w) =
      ∑ g ∈ blockWords n S, φ (numInversions g) := by
  have hb : Monotone fun i => (blockIndex n S i).val := fun _ _ h => monotone_blockIndex h
  refine sum_bij (fun w _ x => blockIndex n S (w.symm x)) (fun w hw => ?_)
    (fun w hw w' hw' h => ?_) (fun g hg => ?_) (fun w hw => ?_)
  · refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
    rw [← card_filter_blockIndex_le hS j]
    exact card_nbij' w.symm w (fun x hx => by simpa using hx) (fun i hi => by simpa using hi)
      (fun x _ => by simp) (fun i _ => by simp)
  · simp only [mem_filter, mem_univ, true_and, descentSet_subset_iff_blockIndex] at hw hw'
    exact eq_of_comp_symm_eq hb hw hw' (funext fun x => congrArg Fin.val (congrFun h x))
  · have hf (t : ℕ) : #{x | (g x).val = t} = #{i | (blockIndex n S i).val = t} := by
      refine card_filter_val_eq_of_card_filter_le_eq (fun j => ?_) t
      rw [(mem_filter.mp hg).2 j, card_filter_blockIndex_le hS j]
    obtain ⟨w, hw, hwg⟩ := exists_perm_comp_symm_eq hb (fun x => (g x).val) hf
    refine ⟨w, mem_filter.mpr ⟨mem_univ _, (descentSet_subset_iff_blockIndex w).mpr hw⟩, ?_⟩
    funext x
    exact Fin.ext (congrFun hwg x)
  · simp only [mem_filter, mem_univ, true_and, descentSet_subset_iff_blockIndex] at hw
    rw [numInversions_blockIndex_comp_symm hw]

/-- `α_n(S) = #(blockWords n S)`. -/
theorem alphaDes_eq_card_blockWords (hS : S ⊆ Icc 1 (n - 1)) :
    alphaDes n S = #(blockWords n S) := by
  simpa [alphaDes] using sum_filter_descentSet_subset_eq_sum_blockWords hS fun _ => (1 : ℕ)

/-- The multinomial coefficient of Proposition 1.4.1 (`alphaDes_eq_multinomial`) is the number of
words in `blockWords n S`. -/
theorem multinomial_eq_card_blockWords (hS : S ⊆ Icc 1 (n - 1)) :
    (Nat.multinomial (insert n S) fun s => s - ((insert 0 S).filter (· < s)).sup id) =
      #(blockWords n S) :=
  (alphaDes_eq_multinomial n S hS).symm.trans (alphaDes_eq_card_blockWords hS)

/-! ### Chains of subsets with prescribed sizes -/

/-- The chain `{x | g x ≤ 0} ⊆ ⋯ ⊆ {x | g x ≤ k - 1}` of a word `g` in `Fin (k + 1)`. -/
def chainOfWord {k : ℕ} (g : Fin n → Fin (k + 1)) : Finset (Finset (Fin n)) :=
  univ.image fun j : Fin k => univ.filter fun x => (g x).val ≤ j.val

/-- `chainOfWord g` is a chain under inclusion. -/
theorem isChain_chainOfWord {k : ℕ} (g : Fin n → Fin (k + 1)) :
    IsChain (· ≤ ·) (chainOfWord g : Set (Finset (Fin n))) := by
  simpa only [chainOfWord, coe_image, coe_univ, Set.image_univ] using
    Monotone.isChain_range fun i j h x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.trans (Fin.le_def.mp h)

/-- For `g ∈ blockWords n S`, the number of members of `chainOfWord g` not containing `x` is
`g x`. -/
theorem card_filter_not_mem_chainOfWord {g : Fin n → Fin (#S + 1)} (hg : g ∈ blockWords n S)
    (x : Fin n) : #{Y ∈ chainOfWord g | x ∉ Y} = (g x).val := by
  simp only [blockWords, mem_filter, mem_univ, true_and] at hg
  have hinj : Function.Injective fun j : Fin #S => ({x | (g x).val ≤ j.val} : Finset (Fin n)) :=
    fun i j h => (S.orderEmbOfFin rfl).injective (by simpa only [hg] using congrArg card h)
  rw [chainOfWord, filter_image, card_image_of_injective _ hinj]
  have : (univ.filter fun j : Fin #S => x ∉ ({x | (g x).val ≤ j.val} : Finset (Fin n))) =
      univ.filter fun j : Fin #S => j.val < (g x).val := by
    ext j
    simp
  rw [this, Fin.card_filter_val_lt]
  have := (g x).isLt
  omega

/-- For `g ∈ blockWords n S`, the set of sizes of the members of `chainOfWord g` is `S`. -/
theorem image_card_chainOfWord {g : Fin n → Fin (#S + 1)} (hg : g ∈ blockWords n S) :
    (chainOfWord g).image card = S := by
  simp only [blockWords, mem_filter, mem_univ, true_and] at hg
  rw [chainOfWord, image_image]
  conv_rhs => rw [← image_orderEmbOfFin_univ S rfl]
  exact image_congr fun j _ => hg j

/-- A chain of subsets of `[n]` whose set of sizes is `S` is `Y₀ ⊆ ⋯ ⊆ Y_{k-1}` with
`#Y_j = a_j`. -/
theorem exists_monotone_of_isChain {c : Finset (Finset (Fin n))}
    (hc : IsChain (· ≤ ·) (c : Set (Finset (Fin n)))) (hcS : c.image card = S) :
    ∃ Y : Fin #S → Finset (Fin n), Monotone Y ∧ (∀ j, #(Y j) = S.orderEmbOfFin rfl j) ∧
      c = univ.image Y := by
  have hex (j : Fin #S) : ∃ Y ∈ c, #Y = S.orderEmbOfFin rfl j :=
    mem_image.mp (hcS ▸ orderEmbOfFin_mem S rfl j)
  choose Y hYc hYcard using hex
  have heq {Z Z' : Finset (Fin n)} (hZ : Z ∈ c) (hZ' : Z' ∈ c) (h : #Z = #Z') : Z = Z' := by
    rcases eq_or_ne Z Z' with h' | h'
    · exact h'
    rcases hc hZ hZ' h' with h'' | h''
    · exact eq_of_subset_of_card_le h'' h.ge
    · exact (eq_of_subset_of_card_le h'' h.le).symm
  refine ⟨Y, fun i j hij => ?_, hYcard, ?_⟩
  · rcases eq_or_ne (Y i) (Y j) with h | h
    · exact h.le
    rcases hc (hYc i) (hYc j) h with h' | h'
    · exact h'
    · have hle := card_le_card h'
      rw [hYcard, hYcard] at hle
      have hji : j ≤ i := (S.orderEmbOfFin rfl).le_iff_le.mp hle
      exact absurd (congrArg Y (le_antisymm hij hji)) h
  · ext Z
    refine ⟨fun hZ => ?_, fun hZ => ?_⟩
    · obtain ⟨j, hj⟩ : #Z ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin, ← hcS]
        exact mem_image_of_mem _ hZ
      exact mem_image.mpr ⟨j, mem_univ _, heq (hYc j) hZ (by rw [hYcard, hj])⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hZ
      exact hYc j

/-- The chains of subsets of `[n]` whose set of sizes is `S` correspond to the words whose
cumulative counts are the elements of `S`. -/
theorem card_chains_eq_card_blockWords [DecidablePred fun c : Finset (Finset (Fin n)) =>
      IsChain (· ≤ ·) (c : Set (Finset (Fin n))) ∧ c.image card = S] :
    #{c : Finset (Finset (Fin n)) | IsChain (· ≤ ·) (c : Set (Finset (Fin n))) ∧
      c.image card = S} = #(blockWords n S) := by
  symm
  refine card_bij (fun g _ => chainOfWord g) (fun g hg => ?_) (fun g hg g' hg' h => ?_)
    (fun c hc => ?_)
  · exact mem_filter.mpr ⟨mem_univ _, isChain_chainOfWord g, image_card_chainOfWord hg⟩
  · funext x
    have h1 := card_filter_not_mem_chainOfWord hg x
    rw [h] at h1
    exact Fin.ext (h1.symm.trans (card_filter_not_mem_chainOfWord hg' x))
  · obtain ⟨-, hc, hcS⟩ := mem_filter.mp hc
    obtain ⟨Y, hYmono, hYcard, rfl⟩ := exists_monotone_of_isChain hc hcS
    have hYinj : Function.Injective Y := fun i j h =>
      (S.orderEmbOfFin rfl).injective (by rw [← hYcard, ← hYcard, h])
    set g : Fin n → Fin (#S + 1) := fun x =>
      ⟨#{j : Fin #S | x ∉ Y j}, Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))⟩ with hgdef
    have hgY (x : Fin n) (j : Fin #S) : (g x).val ≤ j.val ↔ x ∈ Y j := by
      rw [hgdef, card_filter_le_iff_of_le_imp fun a b hab h hx => h (hYmono hab hx)]
      exact not_not
    have hfil (j : Fin #S) : ({x | (g x).val ≤ j.val} : Finset (Fin n)) = Y j := by
      ext x
      simp [hgY]
    refine ⟨g, mem_filter.mpr ⟨mem_univ _, fun j => by rw [hfil, hYcard]⟩, ?_⟩
    simp only [chainOfWord, hfil]

end InvDescent

end EnumerativeCombinatorics
