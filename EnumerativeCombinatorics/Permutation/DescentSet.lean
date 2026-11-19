/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Definitions
public import EnumerativeCombinatorics.InclusionExclusion.SubsetIntervalSum
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Order.Lattice
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.DomMulAct

/-!
# Descent sets, `α_n(S)`, `β_n(S)` and Euler numbers

Results of Section 1.4 of Stanley, *Enumerative Combinatorics* Vol. 1, pp. 38-39: the relations
(1.33) and (1.34) between `α_n(S)` and `β_n(S)`, the multinomial formula (1.35) for `α_n(S)`
(Proposition 1.4.1), and the description of the Euler number `E_n` by reverse alternating
permutations.

## Main definitions

* `IsReverseAlternating`: a word `w : Fin n → α` over a linear order satisfies
  `w₁ < w₂ > w₃ < ⋯` (applied to a permutation `w` through `⇑w`).
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A word is reverse alternating if `w₁ < w₂ > w₃ < ⋯`. -/
def IsReverseAlternating (w : Fin n → α) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (Even i.val ↔ w i < w j)

/-- A word `w` is reverse alternating if and only if, for all consecutive indices `i` and
`j = i + 1`, `w i < w j` holds exactly when `i` is even. -/
theorem isReverseAlternating_iff {w : Fin n → α} :
    IsReverseAlternating w ↔ ∀ i j : Fin n, j.val = i.val + 1 → (Even i.val ↔ w i < w j) :=
  Iff.rfl

/-- Being reverse alternating is decidable. -/
instance (w : Fin n → α) : Decidable (IsReverseAlternating w) := by
  unfold IsReverseAlternating; infer_instance

example : eulerNumber 4 = 5 := by decide

example : betaDes 3 {1} = 2 := by decide

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- Equation (1.33): `α_n(S) = ∑_{T ⊆ S} β_n(T)`. -/
@[enumerative_combinatorics "lem_1_4_p38_alpha_sum"]
theorem alphaDes_eq_sum_betaDes (n : ℕ) (S : Finset ℕ) :
    alphaDes n S = ∑ T ∈ S.powerset, betaDes n T := by
  unfold alphaDes betaDes
  rw [card_eq_sum_card_fiberwise (f := fun w : Equiv.Perm (Fin n) => descentSet ⇑w)
    (t := S.powerset) fun w hw => by simpa using hw]
  refine sum_congr rfl fun T hT => ?_
  rw [filter_filter]
  congr 1
  exact filter_congr fun w _ => ⟨fun h => h.2, fun h => ⟨h ▸ mem_powerset.mp hT, h⟩⟩

/-- Equation (1.34): `β_n(S) = ∑_{T ⊆ S} (-1) ^ #(S - T) α_n(T)`. -/
@[enumerative_combinatorics "lem_1_4_p38_beta_inclusion_exclusion"]
theorem betaDes_eq_sum_alphaDes (n : ℕ) (S : Finset ℕ) :
    (betaDes n S : ℤ) = ∑ T ∈ S.powerset, (-1) ^ (S \ T).card * (alphaDes n T : ℤ) := by
  simp_rw [alphaDes_eq_sum_betaDes, Nat.cast_sum, mul_sum]
  rw [sum_comm' (t' := S.powerset) (s' := fun U => S.powerset.filter (U ⊆ ·))
    fun T U => by grind [Finset.Subset.trans]]
  rw [sum_congr rfl fun U hU => by
    rw [← sum_mul, sum_Icc_neg_one_pow_card_sdiff_right (mem_powerset.mp hU)
      (S.powerset.filter (U ⊆ ·)) fun T => by rw [mem_filter, mem_powerset, and_comm],
      ite_mul, one_mul, zero_mul]]
  simp

/-! ### Permutations increasing on the blocks of a monotone labelling

For a monotone `b : Fin n → ℕ`, whose fibres are the blocks of consecutive positions, we count the
permutations `w` that increase across adjacent positions of a common block: there are
`n! / ∏ (block sizes)!` of them. Such a `w` is determined by `b ∘ w⁻¹`, which records the block
each value is placed in, and every labelling of values with the right fibre sizes arises. -/

section BlockIncreasing

variable {n : ℕ} {b : Fin n → ℕ}

/-- A permutation increasing across adjacent positions of each block of a monotone labelling is
increasing on each block. -/
theorem lt_of_block_adjacent_lt (hb : Monotone b) {w : Equiv.Perm (Fin n)}
    (hw : ∀ i j : Fin n, j.val = i.val + 1 → b i = b j → w i < w j)
    {i j : Fin n} (hij : i < j) (hbij : b i = b j) : w i < w j := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact absurd (Fin.lt_def.mp hij) (Nat.not_lt_zero _)
  | succ m ih =>
    have hm : m < n := by omega
    have hij' : i.val < m + 1 := hij
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij' with h | h
    · have hk1 : b i ≤ b ⟨m, hm⟩ := hb (Fin.le_def.mpr (show i.val ≤ m by omega))
      have hk2 : b ⟨m, hm⟩ ≤ b ⟨m + 1, hj⟩ := hb (Fin.le_def.mpr (show m ≤ m + 1 by omega))
      exact (ih hm (Fin.lt_def.mpr h) (by omega)).trans (hw _ _ rfl (by omega))
    · exact hw i _ (by simp [h]) hbij

/-- The position `w⁻¹ v` of a value `v` is the number of positions in earlier blocks plus the
number of smaller values in the same block. -/
theorem symm_apply_val_eq_card (hb : Monotone b) {w : Equiv.Perm (Fin n)}
    (hw : ∀ i j : Fin n, j.val = i.val + 1 → b i = b j → w i < w j) (v : Fin n) :
    (w.symm v).val =
      #{i | b i < b (w.symm v)} + #{x | x < v ∧ b (w.symm x) = b (w.symm v)} := by
  set i := w.symm v with hi
  have hwi : w i = v := by simp [hi]
  have h1 : #{x | x < v ∧ b (w.symm x) = b i} = #{k | k < i ∧ b k = b i} := by
    refine card_nbij' w.symm w (fun x hx => ?_) (fun k hk => ?_) (fun x _ => by simp)
      (fun k _ => by simp)
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      refine ⟨lt_of_not_ge fun h => ?_, hx.2⟩
      rcases h.lt_or_eq with h' | h'
      · have := lt_of_block_adjacent_lt hb hw h' hx.2.symm
        rw [hwi, Equiv.apply_symm_apply] at this
        exact lt_asymm hx.1 this
      · rw [h', Equiv.apply_symm_apply] at hwi
        exact hx.1.ne hwi
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk ⊢
      refine ⟨?_, by simpa using hk.2⟩
      rw [← hwi]
      exact lt_of_block_adjacent_lt hb hw hk.1 hk.2
  have h2 : #{k | b k < b i} + #{k | k < i ∧ b k = b i} = i.val := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun k _ h1 h2 => h1.ne h2.2),
      ← filter_or, ← Fin.card_Iio i]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_Iio]
    exact ⟨fun h => h.elim (fun h => lt_of_not_ge fun hk => h.not_ge (hb hk)) And.left,
      fun hk => (hb hk.le).lt_or_eq.imp_right (⟨hk, ·⟩)⟩
  omega

/-- A permutation increasing on the blocks is determined by the block each value is placed in. -/
theorem eq_of_comp_symm_eq (hb : Monotone b) {w w' : Equiv.Perm (Fin n)}
    (hw : ∀ i j : Fin n, j.val = i.val + 1 → b i = b j → w i < w j)
    (hw' : ∀ i j : Fin n, j.val = i.val + 1 → b i = b j → w' i < w' j)
    (h : b ∘ w.symm = b ∘ w'.symm) : w = w' := by
  have h' : ∀ x, b (w.symm x) = b (w'.symm x) := congrFun h
  have : w.symm = w'.symm := by
    ext v
    rw [symm_apply_val_eq_card hb hw, symm_apply_val_eq_card hb hw']
    simp only [h']
  exact Equiv.symm_bijective.injective this

/-- For monotone `b`, a position lies before the end of the blocks below `t` iff its block is
below `t`. -/
theorem val_lt_card_filter_lt_iff (hb : Monotone b) (i : Fin n) (t : ℕ) :
    i.val < #{j | b j < t} ↔ b i < t := by
  constructor
  · intro hi
    by_contra h
    have hsub : ({j | b j < t} : Finset (Fin n)) ⊆ Iio i := fun j hj => by
      simp only [mem_filter, mem_univ, true_and, mem_Iio] at hj ⊢
      exact lt_of_not_ge fun hji => h ((hb hji).trans_lt hj)
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Iic i ⊆ ({j | b j < t} : Finset (Fin n)) := fun j hj => by
      simp only [mem_filter, mem_univ, true_and, mem_Iic] at hj ⊢
      exact (hb hj).trans_lt h
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

/-- The positions with label below `t + 1` are those with label below `t` or equal to `t`. -/
theorem card_filter_lt_add_one (b : Fin n → ℕ) (t : ℕ) :
    #{i | b i < t + 1} = #{i | b i < t} + #{i | b i = t} := by
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun k _ h1 h2 => h1.ne h2), ← filter_or]
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- Fewer values below `v` share the label of `v` than values in total. -/
theorem card_filter_lt_and_eq_lt (f : Fin n → ℕ) (v : Fin n) :
    #{x | x < v ∧ f x = f v} < #{x | f x = f v} := by
  refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.2
  · have := h (by simp : v ∈ ({x | f x = f v} : Finset (Fin n)))
    simp at this

/-- For `v < v'` with the same label, fewer values below `v` than below `v'` share it. -/
theorem card_filter_lt_and_eq_lt_of_lt (f : Fin n → ℕ) {v v' : Fin n} (hvv' : v < v')
    (hf : f v = f v') : #{x | x < v ∧ f x = f v} < #{x | x < v' ∧ f x = f v'} := by
  refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hx.1.trans hvv', hf ▸ hx.2⟩
  · have := h (show v ∈ ({x | x < v' ∧ f x = f v'} : Finset (Fin n)) by simp [hvv', hf])
    simp at this

/-- Every labelling `f` of the values with the fibre sizes of `b` is `b ∘ w⁻¹` for a permutation
`w` increasing on the blocks: place the values labelled `t`, in increasing order, in block `t`. -/
theorem exists_perm_comp_symm_eq (hb : Monotone b) (f : Fin n → ℕ)
    (hf : ∀ t, #{x | f x = t} = #{i | b i = t}) :
    ∃ w : Equiv.Perm (Fin n), (∀ i j : Fin n, j.val = i.val + 1 → b i = b j → w i < w j) ∧
      b ∘ w.symm = f := by
  obtain ⟨p, hp⟩ : ∃ p : Fin n → ℕ,
      ∀ v, p v = #{i | b i < f v} + #{x | x < v ∧ f x = f v} := ⟨_, fun _ => rfl⟩
  have hcount (v : Fin n) : #{x | x < v ∧ f x = f v} < #{i | b i = f v} :=
    hf (f v) ▸ card_filter_lt_and_eq_lt f v
  have hmono (v v' : Fin n) (hvv' : v < v') (hf' : f v = f v') : p v < p v' := by
    have := card_filter_lt_and_eq_lt_of_lt f hvv' hf'
    rw [hp, hp]
    rw [← hf'] at this ⊢
    omega
  have hp_lt (v : Fin n) : p v < n := by
    have h1 := card_filter_lt_add_one b (f v)
    have h2 := hcount v
    have h3 : #{i | b i < f v + 1} ≤ n := (card_le_univ _).trans (by simp)
    rw [hp]
    omega
  set q : Fin n → Fin n := fun v => ⟨p v, hp_lt v⟩ with hq
  have hbq (v : Fin n) : b (q v) = f v := by
    have ha : ¬ b (q v) < f v := fun h => by
      have := (val_lt_card_filter_lt_iff hb _ _).mpr h
      simp only [hq, hp] at this
      omega
    have hb' : b (q v) < f v + 1 := (val_lt_card_filter_lt_iff hb _ _).mp (by
      have h1 := card_filter_lt_add_one b (f v)
      have h2 := hcount v
      simp only [hq, hp]
      omega)
    omega
  have hinj : Function.Injective q := by
    intro v v' h
    have hf' : f v = f v' := by rw [← hbq v, ← hbq v', h]
    have hpv : p v = p v' := congrArg Fin.val h
    rcases lt_trichotomy v v' with hlt | heq | hgt
    · exact absurd hpv (hmono v v' hlt hf').ne
    · exact heq
    · exact absurd hpv (hmono v' v hgt hf'.symm).ne'
  set u := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hinj)
  have huq (v : Fin n) : u v = q v := rfl
  refine ⟨u.symm, fun i j hij hbij => ?_, ?_⟩
  · have hi : q (u.symm i) = i := by rw [← huq, Equiv.apply_symm_apply]
    have hj : q (u.symm j) = j := by rw [← huq, Equiv.apply_symm_apply]
    have hf' : f (u.symm i) = f (u.symm j) := by rw [← hbq, ← hbq, hi, hj, hbij]
    rcases lt_trichotomy (u.symm i) (u.symm j) with hlt | heq | hgt
    · exact hlt
    · rw [heq, hj] at hi
      omega
    · have := hmono _ _ hgt hf'.symm
      have hi' : p (u.symm i) = i.val := congrArg Fin.val hi
      have hj' : p (u.symm j) = j.val := congrArg Fin.val hj
      omega
  · funext v
    simp only [Function.comp_apply, Equiv.symm_symm, huq, hbq]

/-- If `b ∘ g = b`, then `b ∘ (w * g⁻¹)⁻¹ = b ∘ w⁻¹`. -/
theorem comp_symm_mul_inv {w g : Equiv.Perm (Fin n)} (hg : b ∘ g = b) :
    b ∘ (w * g⁻¹).symm = b ∘ w.symm := by
  funext x
  simpa [Equiv.Perm.mul_def, Equiv.Perm.inv_def] using congrFun hg (w.symm x)

/-- The number of permutations increasing on the blocks of a monotone labelling `b`, times the
product of the factorials of the block sizes, is `n!`. -/
theorem card_block_increasing_mul_prod_factorial (hb : Monotone b) :
    #{w : Equiv.Perm (Fin n) | ∀ i j : Fin n, j.val = i.val + 1 → b i = b j → w i < w j} *
      ∏ t ∈ univ.image b, (Fintype.card {a // b a = t}).factorial = n.factorial := by
  rw [← DomMulAct.stabilizer_card', ← Fintype.card_coe, ← Fintype.card_prod]
  refine (Fintype.card_of_bijective (f := fun x => x.1.1 * x.2.1⁻¹) ⟨?_, fun σ => ?_⟩).trans
    (by rw [Fintype.card_perm, Fintype.card_fin])
  · rintro ⟨⟨w, hw⟩, ⟨g, hg⟩⟩ ⟨⟨w', hw'⟩, ⟨g', hg'⟩⟩ h
    simp only [mem_filter, mem_univ, true_and] at hw hw' h
    have hb' : b ∘ w.symm = b ∘ w'.symm := by
      rw [← comp_symm_mul_inv (w := w) hg, ← comp_symm_mul_inv (w := w') hg', h]
    obtain rfl := eq_of_comp_symm_eq hb hw hw' hb'
    obtain rfl : g = g' := inv_injective (mul_left_cancel h)
    rfl
  · have hf (t : ℕ) : #{x | (b ∘ σ.symm) x = t} = #{i | b i = t} := by
      refine card_nbij' σ.symm σ (fun x hx => ?_) (fun k hk => ?_) (fun x _ => by simp)
        (fun k _ => by simp)
      · simpa using hx
      · simpa using hk
    obtain ⟨w, hw, hwσ⟩ := exists_perm_comp_symm_eq hb _ hf
    refine ⟨⟨⟨w, by simpa using hw⟩, ⟨σ⁻¹ * w, ?_⟩⟩, ?_⟩
    · funext y
      have := congrFun hwσ (w y)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      simp [Equiv.Perm.inv_def, ← this]
    · simp [mul_inv_rev, ← mul_assoc]

end BlockIncreasing

/-! ### The blocks cut out by a descent set -/

section BlockEnd

/-- The end of the block of the `0`-based position `i` when `[n]` is cut after each element of
`S`: the least element of `S ∪ {n}` exceeding `i`. -/
def blockEnd (n : ℕ) (S : Finset ℕ) (i : Fin n) : ℕ :=
  ((insert n S).filter (i.val < ·)).min' ⟨n, by simp [i.isLt]⟩

variable {n : ℕ} {S : Finset ℕ}

/-- `blockEnd n S i` lies in `S ∪ {n}` and exceeds `i`. -/
theorem blockEnd_mem (i : Fin n) : blockEnd n S i ∈ insert n S ∧ i.val < blockEnd n S i := by
  simpa [blockEnd] using min'_mem ((insert n S).filter (i.val < ·)) ⟨n, by simp [i.isLt]⟩

/-- `blockEnd n S i` is at most every element of `S ∪ {n}` exceeding `i`. -/
theorem blockEnd_le {i : Fin n} {t : ℕ} (ht : t ∈ insert n S) (hit : i.val < t) :
    blockEnd n S i ≤ t :=
  min'_le _ _ (mem_filter.mpr ⟨ht, hit⟩)

/-- `blockEnd n S` is monotone in the position. -/
theorem monotone_blockEnd : Monotone (blockEnd n S) := fun _ i' hii' =>
  blockEnd_le (blockEnd_mem i').1 (lt_of_le_of_lt (Fin.le_def.mp hii') (blockEnd_mem i').2)

/-- Every element of `S ∪ {n}` is at most `n` when `S ⊆ [n - 1]`. -/
theorem le_of_mem_insert_of_subset_Icc (hS : S ⊆ Icc 1 (n - 1)) {t : ℕ}
    (ht : t ∈ insert n S) : t ≤ n :=
  (mem_insert.mp ht).elim le_of_eq fun h => by
    have := mem_Icc.mp (hS h)
    omega

/-- Adjacent positions `i` and `j = i + 1` lie in one block iff `j` is not a cut point. -/
theorem blockEnd_eq_blockEnd_iff {i j : Fin n} (hij : j.val = i.val + 1) :
    blockEnd n S i = blockEnd n S j ↔ j.val ∉ S := by
  constructor
  · intro h hjS
    have h1 : blockEnd n S i ≤ j.val := blockEnd_le (mem_insert_of_mem hjS) (by omega)
    have h2 := (blockEnd_mem (S := S) j).2
    omega
  · intro hjS
    refine le_antisymm (monotone_blockEnd (Fin.le_def.mpr (by omega))) (blockEnd_le
      (blockEnd_mem i).1 ?_)
    have h1 := blockEnd_mem (S := S) i
    refine lt_of_le_of_ne (by omega) fun h => ?_
    rw [← h] at h1
    rcases mem_insert.mp h1.1 with h' | h'
    · exact absurd j.isLt (by omega)
    · exact hjS h'

/-- `D(w) ⊆ S` iff `w` increases across adjacent positions of each block. -/
theorem descentSet_subset_iff (w : Equiv.Perm (Fin n)) :
    descentSet ⇑w ⊆ S ↔
      ∀ i j : Fin n, j.val = i.val + 1 → blockEnd n S i = blockEnd n S j → w i < w j := by
  constructor
  · intro h i j hij hb
    by_contra hlt
    have hne : w j ≠ w i := fun h' => by
      have := w.injective h'
      rw [this] at hij
      omega
    have hmem : i.val + 1 ∈ descentSet ⇑w :=
      mem_image.mpr ⟨i, by simpa using ⟨j, hij, lt_of_le_of_ne (not_lt.mp hlt) hne⟩, rfl⟩
    exact (blockEnd_eq_blockEnd_iff hij).mp hb (hij ▸ h hmem)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hij, hwj⟩ := by simpa using hi
    by_contra hS
    exact lt_asymm hwj (h i j hij ((blockEnd_eq_blockEnd_iff hij).mpr (hij ▸ hS)))

/-- For `t ∈ S ∪ {n}`, the block ending at `t` consists of the positions from the previous cut
point (or `0`) up to `t`. -/
theorem blockEnd_eq_iff (hS : S ⊆ Icc 1 (n - 1)) {t : ℕ} (ht : t ∈ insert n S) (i : Fin n) :
    blockEnd n S i = t ↔ ((insert 0 S).filter (· < t)).sup id ≤ i.val ∧ i.val < t := by
  have htn := le_of_mem_insert_of_subset_Icc hS ht
  constructor
  · rintro rfl
    refine ⟨Finset.sup_le fun s hs => ?_, (blockEnd_mem i).2⟩
    obtain ⟨hs, hst⟩ := mem_filter.mp hs
    rcases mem_insert.mp hs with rfl | hs
    · exact Nat.zero_le _
    · by_contra hlt
      have := blockEnd_le (mem_insert_of_mem hs) (lt_of_not_ge hlt)
      simp only [id] at hlt
      omega
  · rintro ⟨hprev, hit⟩
    refine le_antisymm (blockEnd_le ht hit) (not_lt.mp fun hlt => ?_)
    obtain ⟨he, hie⟩ := blockEnd_mem (S := S) i
    rcases mem_insert.mp he with he | he
    · omega
    · have := le_sup (f := id) (s := (insert 0 S).filter (· < t))
        (mem_filter.mpr ⟨mem_insert_of_mem he, hlt⟩)
      simp only [id] at this
      omega

/-- The block ending at `t ∈ S ∪ {n}` has `t - t'` positions, `t'` the previous cut point. -/
theorem card_filter_blockEnd_eq (hS : S ⊆ Icc 1 (n - 1)) {t : ℕ} (ht : t ∈ insert n S) :
    #{i | blockEnd n S i = t} = t - ((insert 0 S).filter (· < t)).sup id := by
  have htn := le_of_mem_insert_of_subset_Icc hS ht
  rw [← Nat.card_Ico]
  refine card_bij (fun i _ => i.val) (fun i hi => ?_) (fun i _ i' _ h => Fin.ext h)
    (fun k hk => ?_)
  · rw [mem_filter, blockEnd_eq_iff hS ht] at hi
    exact mem_Ico.mpr hi.2
  · have hk' := mem_Ico.mp hk
    exact ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, (blockEnd_eq_iff hS ht _).mpr hk'⟩, rfl⟩

/-- For `n ≥ 1`, every element of `S ∪ {n}` ends a block. -/
theorem image_univ_blockEnd (hn : 0 < n) (hS : S ⊆ Icc 1 (n - 1)) :
    univ.image (blockEnd n S) = insert n S := by
  ext t
  refine ⟨fun h => ?_, fun ht => ?_⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact (blockEnd_mem i).1
  · have ht1 : 1 ≤ t ∧ t ≤ n := by
      rcases mem_insert.mp ht with rfl | h
      · exact ⟨hn, le_rfl⟩
      · have := mem_Icc.mp (hS h)
        omega
    refine mem_image.mpr ⟨⟨t - 1, by omega⟩, mem_univ _, (blockEnd_eq_iff hS ht _).mpr ⟨?_, ?_⟩⟩
    · have : ((insert 0 S).filter (· < t)).sup id < t :=
        (Finset.sup_lt_iff (by simp only [bot_eq_zero']; omega)).mpr fun _ hs =>
          (mem_filter.mp hs).2
      simp only
      omega
    · simp only
      omega

end BlockEnd

/-- Proposition 1.4.1, equation (1.35): if `S = {s₁ < ⋯ < s_k} ⊆ [n - 1]`, then
`α_n(S)` is the multinomial coefficient `(n; s₁, s₂ - s₁, …, s_k - s_{k-1}, n - s_k)`. The parts
are indexed by `S ∪ {n} = {s₁, …, s_k, n}`: the part of `s` is `s` minus the largest element of
`S ∪ {0}` below `s`, i.e. `s_i - s_{i-1}` with `s₀ = 0`, and `n - s_k` for `s = n`. -/
@[enumerative_combinatorics "prop_1_4_1"]
theorem alphaDes_eq_multinomial (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 (n - 1)) :
    alphaDes n S =
      Nat.multinomial (insert n S) fun s => s - ((insert 0 S).filter (· < s)).sup id := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : S = ∅ := subset_empty.mp (by simpa using hS)
    decide
  have hW : alphaDes n S = #{w : Equiv.Perm (Fin n) |
      ∀ i j : Fin n, j.val = i.val + 1 → blockEnd n S i = blockEnd n S j → w i < w j} :=
    congrArg card (filter_congr fun w _ => descentSet_subset_iff w)
  have hcard := card_block_increasing_mul_prod_factorial (monotone_blockEnd (n := n) (S := S))
  rw [image_univ_blockEnd hn hS, prod_congr rfl fun t ht => by
    rw [Fintype.card_subtype, card_filter_blockEnd_eq hS ht]] at hcard
  have hsum : ∑ t ∈ insert n S, (t - ((insert 0 S).filter (· < t)).sup id) = n := by
    rw [← image_univ_blockEnd hn hS]
    conv_rhs => rw [← Fintype.card_fin n, ← card_univ, card_eq_sum_card_image (blockEnd n S) univ]
    refine sum_congr rfl fun t ht => ?_
    rw [image_univ_blockEnd hn hS] at ht
    rw [card_filter_blockEnd_eq hS ht]
  have hspec := Nat.multinomial_spec (insert n S) fun s => s - ((insert 0 S).filter (· < s)).sup id
  rw [hsum] at hspec
  have hpos : 0 < ∏ t ∈ insert n S, (t - ((insert 0 S).filter (· < t)).sup id).factorial :=
    prod_pos fun t _ => Nat.factorial_pos _
  rw [hW]
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [hcard, mul_comm, hspec]

/-- The Euler number `E_n` is also the number of reverse alternating permutations of `[n]`. -/
@[enumerative_combinatorics "lem_1_4_p39_euler_reverse"]
theorem eulerNumber_eq_card_isReverseAlternating (n : ℕ) :
    eulerNumber n = #{w : Equiv.Perm (Fin n) | IsReverseAlternating ⇑w} := by
  have hrev (w : Equiv.Perm (Fin n)) : Fin.revPerm * (Fin.revPerm * w) = w := by
    ext i
    simp
  refine card_nbij' (Fin.revPerm * ·) (Fin.revPerm * ·) ?_ ?_ (fun w _ => hrev w)
    (fun w _ => hrev w) <;>
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    intro i j hij
    simpa [Fin.rev_lt_rev] using hw i j hij

example : alphaDes 3 {1} = 3 := by decide

example : alphaDes 4 {1, 3} = 12 := by decide

example :
    Nat.multinomial (insert 4 {1, 3})
        (fun s => s - ((insert 0 ({1, 3} : Finset ℕ)).filter (· < s)).sup id) = 12 := by
  decide

end EnumerativeCombinatorics
