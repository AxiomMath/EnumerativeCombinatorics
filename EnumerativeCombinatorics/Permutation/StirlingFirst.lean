/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.CycleIndicator
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Stirling numbers of the first kind

Section 1.3 of Stanley, *Enumerative Combinatorics* Vol. 1, from Lemma 1.3.6 to
Corollary 1.3.11. The book defines `c(n, k)` as the number of permutations of `[n]` with exactly
`k` cycles; Mathlib's `Nat.stirlingFirst` is defined by the recurrence of Lemma 1.3.6, and
`card_numCycles_eq_stirlingFirst` identifies the two. The signed Stirling number `s(n, k)` is
`stirlingFirstSigned`.

Main statements: the recurrence for `c(n, k)` (Lemma 1.3.6), the expansion
`∑ c(n, k) t^k = t (t + 1) ⋯ (t + n - 1)` (Proposition 1.3.7), and two further interpretations of
`c(n, k)`, by integer sequences (Proposition 1.3.10) and by left-to-right maxima
(Corollary 1.3.11).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

section NumCycles

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of cycles of `σ` is its number of fixed points plus its number of nontrivial
cycles. -/
theorem numCycles_eq_card_sub_add (σ : Perm α) :
    numCycles σ = (Fintype.card α - #σ.support) + Multiset.card σ.cycleType := by
  simp [numCycles, parts_partition, add_comm]

/-- Adjoining a fixed point adds one cycle. -/
theorem numCycles_optionCongr (σ : Perm α) :
    numCycles (σ.optionCongr : Perm (Option α)) = numCycles σ + 1 := by
  let f : α ≃ {o : Option α // o ≠ none} :=
    { toFun a := ⟨some a, by simp⟩
      invFun o := o.1.get (Option.ne_none_iff_isSome.mp o.2)
      left_inv a := by simp
      right_inv := by rintro ⟨(_ | a), h⟩ <;> simp at h ⊢ }
  have hf : σ.optionCongr = σ.extendDomain f := by
    ext o
    cases o with
    | none => simp [Equiv.Perm.extendDomain_apply_not_subtype]
    | some a =>
      rw [Equiv.Perm.extendDomain_apply_subtype _ _ (by simp)]
      simp [f]
  rw [numCycles_eq_card_sub_add, numCycles_eq_card_sub_add, hf, cycleType_extendDomain,
    card_support_extend_domain, Fintype.card_option]
  have := card_le_univ σ.support
  omega

/-- Swapping two fixed points `z ≠ y` of `τ` turns them into a single `2`-cycle. -/
theorem numCycles_swap_mul_of_fixed (τ : Perm α) {z y : α}
    (hz : τ z = z) (hy : τ y = y) (hzy : z ≠ y) :
    numCycles (swap z y * τ) + 1 = numCycles τ := by
  have hdis : Disjoint (swap z y) τ := by
    rw [Equiv.Perm.disjoint_iff_eq_or_eq]
    intro w
    by_cases hw : w = z
    · exact Or.inr (hw ▸ hz)
    by_cases hw2 : w = y
    · exact Or.inr (hw2 ▸ hy)
    exact Or.inl (swap_apply_of_ne_of_ne hw hw2)
  have hsupp : #(swap z y * τ).support = #τ.support + 2 := by
    rw [hdis.card_support_mul, card_support_swap hzy, add_comm]
  have hle := card_le_univ (swap z y * τ).support
  rw [numCycles_eq_card_sub_add, numCycles_eq_card_sub_add, hdis.cycleType_mul,
    (isCycle_swap hzy).cycleType, card_support_swap hzy, hsupp]
  simp only [Multiset.card_add, Multiset.card_singleton]
  omega

/-- For `z ∉ c.support` and `y ∈ c.support`, every point of the cycle `c` lies in the cycle of
`z` under `swap z y * c`. -/
theorem sameCycle_swap_mul_of_notMem_support {c : Perm α} (hc : c.IsCycle) {z y : α}
    (hy : y ∈ c.support) (hz : z ∉ c.support) {w : α} (hw : w ∈ c.support) :
    SameCycle (swap z y * c) z w := by
  set g : Perm α := swap z y * c with hg
  have hgz : g z = y := by simp [hg, notMem_support.mp hz, swap_apply_left]
  have hgw : ∀ w ∈ c.support, w ≠ c.symm y → g w = c w := by
    intro w hw hwrap
    have hcw_ne_z : c w ≠ z := fun h => hz (h ▸ apply_mem_support.mpr hw)
    have hcw_ne_y : c w ≠ y := fun h => hwrap (by rw [← h, symm_apply_apply])
    simp [hg, swap_apply_of_ne_of_ne hcw_ne_z hcw_ne_y]
  have hstep : ∀ k : ℕ, SameCycle g z ((c ^ k) y) := by
    intro k
    induction k with
    | zero => exact ⟨1, by simpa using hgz⟩
    | succ k ih =>
      by_cases hwrap : (c ^ k) y = c.symm y
      · have : (c ^ (k + 1)) y = y := by rw [pow_succ', mul_apply, hwrap, apply_symm_apply]
        rw [this]
        exact ⟨1, by simpa using hgz⟩
      · obtain ⟨m, hm⟩ := ih
        refine ⟨m + 1, ?_⟩
        have hmem : (c ^ k) y ∈ c.support := pow_apply_mem_support.mpr hy
        rw [add_comm, zpow_add, zpow_one, mul_apply, hm, hgw _ hmem hwrap, pow_succ', mul_apply]
  obtain ⟨k, hk⟩ := hc.exists_pow_eq (mem_support.mp hy) (by simpa using hw)
  rw [← hk]
  exact hstep k

/-- Inserting a point `z` outside the cycle `c`, just before `y ∈ c.support`, gives a cycle
whose support is `c.support` with `z` added. -/
theorem isCycle_swap_mul_of_notMem_support {c : Perm α} (hc : c.IsCycle) {z y : α}
    (hy : y ∈ c.support) (hz : z ∉ c.support) (hzy : z ≠ y) :
    (swap z y * c).IsCycle ∧ (swap z y * c).support = insert z c.support := by
  have hcy : c y ≠ y := mem_support.mp hy
  set g : Perm α := swap z y * c with hg
  have hgz : g z = y := by simp [hg, notMem_support.mp hz, swap_apply_left]
  have hsc : ∀ w ∈ c.support, SameCycle g z w := fun _ hw =>
    sameCycle_swap_mul_of_notMem_support hc hy hz hw
  have hsupp : g.support = insert z c.support := by
    ext w
    simp only [Finset.mem_insert]
    constructor
    · intro hwg
      by_cases hwz : w = z
      · exact Or.inl hwz
      · refine Or.inr (by_contra fun hwc => ?_)
        have hcwfix : c w = w := notMem_support.mp hwc
        have hwy : w ≠ y := by
          rintro rfl
          exact hcy hcwfix
        exact mem_support.mp hwg (by simp [hg, hcwfix, swap_apply_of_ne_of_ne hwz hwy])
    · rintro (rfl | hw)
      · exact mem_support.mpr (hgz.trans_ne hzy.symm)
      · exact mem_support.mpr fun hfix => hz ((hsc w hw).eq_of_right hfix ▸ hw)
  refine ⟨⟨z, hgz.trans_ne hzy.symm, fun v hv => ?_⟩, hsupp⟩
  rcases Finset.mem_insert.mp (hsupp ▸ mem_support.mpr hv) with rfl | hvc
  · exact SameCycle.refl _ _
  · exact hsc v hvc

/-- Inserting a fixed point `z` of `τ` into the nontrivial cycle through `y` removes one
cycle. -/
theorem numCycles_swap_mul_of_mem_support {τ : Perm α} {z y : α}
    (hz : τ z = z) (hy : y ∈ τ.support) (hzy : z ≠ y) :
    numCycles (swap z y * τ) + 1 = numCycles τ := by
  set c : Perm α := τ.cycleOf y with hc_def
  have hc_mem : c ∈ τ.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr hy
  have hc_cyc : c.IsCycle := isCycle_cycleOf _ (mem_support.mp hy)
  set τ' : Perm α := τ * c⁻¹ with hτ'_def
  have hdis : Disjoint τ' c := disjoint_mul_inv_of_mem_cycleFactorsFinset hc_mem
  have hτeq : τ = c * τ' := by
    rw [← hdis.commute.eq, hτ'_def, mul_assoc, inv_mul_cancel, mul_one]
  have hy_c : y ∈ c.support := mem_support_cycleOf_iff.mpr ⟨SameCycle.rfl, hy⟩
  have hz_c : z ∉ c.support := by
    rw [hc_def, mem_support_cycleOf_iff]
    rintro ⟨hsame, _⟩
    exact hzy (hsame.eq_of_right hz).symm
  have hcinvz : c⁻¹ z = z := Equiv.Perm.inv_eq_iff_eq.mpr (notMem_support.mp hz_c).symm
  have hz_τ' : z ∉ τ'.support := by
    simp [hτ'_def, mul_apply, hcinvz, hz]
  obtain ⟨hgcyc, hgsupp⟩ := isCycle_swap_mul_of_notMem_support hc_cyc hy_c hz_c hzy
  have hsplit : swap z y * τ = (swap z y * c) * τ' := by rw [hτeq, ← mul_assoc]
  have hdis_g : Disjoint (swap z y * c) τ' := by
    rw [disjoint_iff_disjoint_support, hgsupp, Finset.disjoint_insert_left]
    exact ⟨hz_τ', hdis.symm.disjoint_support⟩
  have hct : Multiset.card (swap z y * τ).cycleType = Multiset.card τ.cycleType := by
    rw [hsplit, hdis_g.cycleType_mul, hτeq, hdis.symm.cycleType_mul, Multiset.card_add,
      Multiset.card_add, hgcyc.cycleType, hc_cyc.cycleType, Multiset.card_singleton,
      Multiset.card_singleton]
  have hsupp : #(swap z y * τ).support = #τ.support + 1 := by
    rw [hsplit, hdis_g.card_support_mul, hgsupp, Finset.card_insert_of_notMem hz_c, hτeq,
      hdis.symm.card_support_mul]
    ring
  have hle := card_le_univ (swap z y * τ).support
  rw [numCycles_eq_card_sub_add, numCycles_eq_card_sub_add, hct, hsupp]
  omega

/-- The number of cycles of `decomposeOption.symm (i, σ) = swap none i * optionCongr σ`:
`none` is a new fixed point when `i = none`, and is inserted into the cycle of `i` otherwise. -/
theorem numCycles_decomposeOption_symm (i : Option α) (σ : Perm α) :
    numCycles (decomposeOption.symm (i, σ)) =
      if i = none then numCycles σ + 1 else numCycles σ := by
  rw [Equiv.Perm.decomposeOption_symm_apply]
  have h2 := numCycles_optionCongr σ
  cases i with
  | none =>
    rw [swap_self, if_pos rfl, show Equiv.refl (Option α) = 1 from rfl, one_mul]
    exact h2
  | some a =>
    simp only [reduceCtorEq, if_false]
    have hnone : (σ.optionCongr) none = none := by simp
    have hzy : (none : Option α) ≠ some a := by simp
    by_cases ha : σ a = a
    · have h1 := numCycles_swap_mul_of_fixed (σ.optionCongr) hnone (by simp [ha]) hzy
      omega
    · have h1 := numCycles_swap_mul_of_mem_support (τ := σ.optionCongr) hnone
        (by rw [Equiv.Perm.mem_support]; simp [ha]) hzy
      omega

/-- The number of cycles is invariant under transport along an equivalence. -/
theorem numCycles_permCongr {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Perm α) :
    numCycles (e.permCongr σ) = numCycles σ := by
  have heq : e.permCongr σ =
      σ.extendDomain (e.trans (Equiv.subtypeUnivEquiv fun _ => trivial).symm) := by
    ext b
    rw [Equiv.Perm.extendDomain_apply_subtype _ _ trivial]
    simp [Equiv.permCongr_apply, Equiv.subtypeUnivEquiv]
  rw [numCycles_eq_card_sub_add, numCycles_eq_card_sub_add, heq, cycleType_extendDomain,
    card_support_extend_domain, Fintype.card_congr e]

/-- Permutations of `Option α` with `k + 1` cycles number `card α` times those of `α` with
`k + 1` cycles, plus those of `α` with `k` cycles. -/
theorem card_numCycles_option (k : ℕ) :
    (univ.filter fun w : Perm (Option α) => numCycles w = k + 1).card =
      Fintype.card α * (univ.filter fun w : Perm α => numCycles w = k + 1).card +
        (univ.filter fun w : Perm α => numCycles w = k).card := by
  simp only [card_filter]
  rw [← Equiv.sum_comp decomposeOption.symm, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [numCycles_decomposeOption_symm, if_true, reduceCtorEq, if_false, add_left_inj,
    sum_const, card_univ, smul_eq_mul]
  rw [add_comm]

/-- A permutation of a finite type `α` has at most `Fintype.card α` cycles. -/
theorem numCycles_le_card (w : Perm α) : numCycles w ≤ Fintype.card α := by
  have h := Multiset.card_nsmul_le_sum (s := w.partition.parts) (a := 1)
    fun x hx => w.partition.parts_pos hx
  simpa [numCycles, w.partition.parts_sum] using h

end NumCycles

/-- Permutations of `Fin (n + 1)` and of `Option (Fin n)` with `m` cycles are equinumerous. -/
theorem card_numCycles_fin_congr (n m : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin (n + 1)) => numCycles w = m).card =
      (univ.filter fun w : Equiv.Perm (Option (Fin n)) => numCycles w = m).card :=
  card_equiv (finSuccEquiv n).permCongr fun w => by simp [numCycles_permCongr]

/-- `c(0, 0) = 1`: the empty permutation has no cycles. -/
@[enumerative_combinatorics "lem_1_3_p32_stirling_first_zero_zero"]
theorem card_numCycles_fin_zero_zero :
    (univ.filter fun w : Equiv.Perm (Fin 0) => numCycles w = 0).card = 1 := by
  decide

/-- `c(n, 0) = 0` for `n ≥ 1`: a permutation of a nonempty set has a cycle. -/
@[enumerative_combinatorics "lem_1_3_p32_stirling_first_zero_right"]
theorem card_numCycles_zero_right {n : ℕ} (hn : 1 ≤ n) :
    (univ.filter fun w : Equiv.Perm (Fin n) => numCycles w = 0).card = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w _ h => ?_)
  have hsum := w.partition.parts_sum
  rw [Multiset.card_eq_zero.mp h, Multiset.sum_zero, Fintype.card_fin] at hsum
  omega

/-- `c(n, k) = 0` for `n < k`: a permutation of `[n]` has at most `n` cycles. -/
@[enumerative_combinatorics "lem_1_3_p32_stirling_first_of_lt"]
theorem card_numCycles_of_lt {n k : ℕ} (h : n < k) :
    (univ.filter fun w : Equiv.Perm (Fin n) => numCycles w = k).card = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w _ hw => ?_)
  have := numCycles_le_card w
  rw [Fintype.card_fin] at this
  omega

/-- **Lemma 1.3.6**: `c(n, k) = (n - 1) c(n - 1, k) + c(n - 1, k - 1)` for `n, k ≥ 1`, written
for `n + 1` and `k + 1`, with `c` defined by counting permutations by their number of cycles. -/
@[enumerative_combinatorics "lem_1_3_6"]
theorem card_numCycles_succ_succ (n k : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin (n + 1)) => numCycles w = k + 1).card =
      n * (univ.filter fun w : Equiv.Perm (Fin n) => numCycles w = k + 1).card +
        (univ.filter fun w : Equiv.Perm (Fin n) => numCycles w = k).card := by
  rw [card_numCycles_fin_congr, card_numCycles_option, Fintype.card_fin]

/-- The book's definition of `c(n, k)` is Mathlib's `Nat.stirlingFirst`: the number of
permutations of `[n]` with exactly `k` cycles is `Nat.stirlingFirst n k`. -/
@[enumerative_combinatorics "lem_1_3_p32_card_numCycles"]
theorem card_numCycles_eq_stirlingFirst (n k : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => numCycles w = k).card = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact card_numCycles_fin_zero_zero
    | succ k => exact card_numCycles_of_lt (Nat.succ_pos k)
  | succ n ih =>
    cases k with
    | zero => exact card_numCycles_zero_right (Nat.succ_pos n)
    | succ k => rw [card_numCycles_succ_succ, ih, ih, Nat.stirlingFirst_succ_succ]

/-- The coefficients of the rising factorial `t (t + 1) ⋯ (t + n - 1)` are the Stirling numbers
of the first kind. -/
theorem coeff_ascPochhammer_nat_eq_stirlingFirst (n m : ℕ) :
    (ascPochhammer ℕ n).coeff m = Nat.stirlingFirst n m := by
  induction n generalizing m with
  | zero => cases m <;> simp [coeff_one]
  | succ n ih =>
    rw [ascPochhammer_succ_right, mul_add, coeff_add, ← C_eq_natCast, coeff_mul_C]
    cases m with
    | zero => rcases n with _ | n <;> simp [ih, Nat.stirlingFirst_succ_zero]
    | succ m =>
      rw [coeff_mul_X, ih, ih, Nat.stirlingFirst_succ_succ, Nat.cast_id]
      ring

/-- **Proposition 1.3.7**: `∑_{k=0}^n c(n, k) t^k = t (t + 1) (t + 2) ⋯ (t + n - 1)`. -/
@[enumerative_combinatorics "prop_1_3_7"]
theorem sum_stirlingFirst_mul_X_pow_eq_ascPochhammer (n : ℕ) :
    ∑ k ∈ range (n + 1), C (Nat.stirlingFirst n k) * X ^ k = ascPochhammer ℕ n := by
  ext m
  rw [finsetSum_coeff, coeff_ascPochhammer_nat_eq_stirlingFirst]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · exact (Nat.stirlingFirst_eq_zero_of_lt (by omega)).symm

/-- The rising factorial `t (t + 1) ⋯ (t + n - 1)` as a product over `range n`. -/
theorem ascPochhammer_eq_prod_range {S : Type*} [CommSemiring S] (n : ℕ) :
    ascPochhammer S n = ∏ j ∈ range n, (X + (j : S[X])) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_right, ih, prod_range_succ]

/-- The generating polynomial of the sequences of Proposition 1.3.10 by their number of zeros
is the rising factorial. -/
theorem sum_X_pow_card_eq_zero_eq_ascPochhammer (n : ℕ) :
    ∑ a ∈ Fintype.piFinset (fun i : Fin n => range (n - (i : ℕ))),
        (X : ℕ[X]) ^ (univ.filter fun i => a i = 0).card = ascPochhammer ℕ n := by
  have hterm : ∀ a : Fin n → ℕ, (X : ℕ[X]) ^ (univ.filter fun i => a i = 0).card =
      ∏ i, if a i = 0 then X else 1 := fun a => by
    rw [← prod_filter, prod_const]
  have hinner : ∀ i : Fin n, ∑ j ∈ range (n - (i : ℕ)), (if j = 0 then (X : ℕ[X]) else 1) =
      X + ((n - 1 - (i : ℕ) : ℕ) : ℕ[X]) := fun i => by
    obtain ⟨m, hm⟩ : ∃ m, n - (i : ℕ) = m + 1 := ⟨n - 1 - i, by omega⟩
    rw [hm, sum_range_succ']
    simp only [Nat.add_one_ne_zero, if_false, sum_const, card_range, nsmul_eq_mul, mul_one,
      if_true]
    rw [add_comm]
    congr 2
    omega
  simp_rw [hterm]
  rw [← prod_univ_sum (fun i : Fin n => range (n - (i : ℕ)))
    (fun _ j => if j = 0 then (X : ℕ[X]) else 1), ascPochhammer_eq_prod_range]
  simp_rw [hinner]
  rw [Fin.prod_univ_eq_prod_range (fun i => X + ((n - 1 - i : ℕ) : ℕ[X])) n,
    prod_range_reflect (fun j => X + (j : ℕ[X])) n]

/-- **Proposition 1.3.10**: the number of integer sequences `(a_1, …, a_n)` with
`0 ≤ a_i ≤ n - i` and exactly `k` values `a_i` equal to `0` is `c(n, k)`. Positions are
`0`-indexed, so the bound on `a i` is `n - 1 - i`, i.e. `a i ∈ range (n - i)`. -/
@[enumerative_combinatorics "prop_1_3_10"]
theorem card_filter_card_eq_zero_eq_stirlingFirst (n k : ℕ) :
    ((Fintype.piFinset fun i : Fin n => range (n - (i : ℕ))).filter fun a =>
        (univ.filter fun i => a i = 0).card = k).card = Nat.stirlingFirst n k := by
  rw [← coeff_ascPochhammer_nat_eq_stirlingFirst, ← sum_X_pow_card_eq_zero_eq_ascPochhammer,
    finsetSum_coeff, card_filter]
  simp only [coeff_X_pow]
  exact sum_congr rfl fun a _ => by simp [eq_comm]

/-- **Corollary 1.3.11**: the number of permutations of `[n]` with exactly `k` left-to-right
maxima is `c(n, k)`. -/
@[enumerative_combinatorics "cor_1_3_11"]
theorem card_ltrMaxima_eq_stirlingFirst (n k : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => (ltrMaxima ⇑w).card = k).card =
      Nat.stirlingFirst n k := by
  obtain ⟨e, he⟩ := exists_equiv_coe_eq_fundamentalWord (n := n)
  rw [← card_numCycles_eq_stirlingFirst]
  refine card_equiv e.symm fun w => ?_
  simp [numCycles_eq_card_ltrMaxima_fundamentalWord, ← he]

example : (univ.filter fun w : Equiv.Perm (Fin 3) => numCycles w = 2).card = 3 := by
  decide +kernel

example : ((Fintype.piFinset fun i : Fin 3 => range (3 - (i : ℕ))).filter fun a =>
    (univ.filter fun i => a i = 0).card = 2).card = 3 := by
  decide

example : (univ.filter fun w : Equiv.Perm (Fin 3) => (ltrMaxima ⇑w).card = 2).card = 3 := by
  decide

end EnumerativeCombinatorics
