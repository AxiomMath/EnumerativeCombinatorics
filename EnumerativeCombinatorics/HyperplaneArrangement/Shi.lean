/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.HyperplaneArrangement.FiniteField

/-!
# The Shi arrangement (Section 3.11.4)

The Shi arrangement `x_i − x_j = 0, 1` (`1 ≤ i < j ≤ n`): its rank (Example 3.11.12), its
characteristic polynomial `χ_{S_n}(x) = x (x − n)^{n−1}` (Theorem 3.11.13), computed by the finite
field method through a bijection with weak ordered partitions, and its numbers of regions and of
relatively bounded regions (Corollary 3.11.14), from Stanley, *Enumerative Combinatorics* Vol. 1,
pp. 330-332.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Module Polynomial Finset

/-! ### The Shi arrangement (pp. 330-332) -/

section Shi

variable (K : Type*) [Field K] [CharZero K]

/-- The functional of the Shi hyperplane indexed by `((i, j), c)` is `x ↦ x_i − x_j`. -/
theorem shi_functional_apply {L : Type*} [Field L] {n : ℕ}
    (q : {p : Fin n × Fin n // p.1 < p.2} × Fin 2) (x : Fin n → L) :
    (shi n).functional L q x = x q.1.1.1 - x q.1.1.2 := by
  rw [IntArrangement.functional_apply]
  simp [shi, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

/-- The Shi hyperplane indexed by `((i, j), c)` is `{x : x_i − x_j = c}`. -/
theorem mem_shi_hyperplaneOver_iff {L : Type*} [Field L] {n : ℕ}
    (q : {p : Fin n × Fin n // p.1 < p.2} × Fin 2) (x : Fin n → L) :
    x ∈ (shi n).hyperplaneOver L q ↔ x q.1.1.1 - x q.1.1.2 = ((q.2 : ℕ) : L) := by
  change (shi n).functional L q x = ((shi n).a q : L) ↔ _
  rw [shi_functional_apply]
  simp [shi]

/-- Over a field of characteristic zero, distinct indices give distinct Shi hyperplanes. -/
theorem shi_hyperplaneOver_injective {n : ℕ} :
    Function.Injective ((shi n).hyperplaneOver K) := by
  rintro ⟨⟨⟨i, j⟩, hij⟩, c⟩ ⟨⟨⟨k, l⟩, hkl⟩, d⟩ h
  simp only at hij hkl
  have key : ∀ x : Fin n → K, x i - x j = ((c : ℕ) : K) → x k - x l = ((d : ℕ) : K) := by
    intro x hx
    have hx' : x ∈ (shi n).hyperplaneOver K ⟨⟨(i, j), hij⟩, c⟩ :=
      (mem_shi_hyperplaneOver_iff _ _).2 hx
    rw [h] at hx'
    exact (mem_shi_hyperplaneOver_iff _ _).1 hx'
  have h0 := key (Pi.single i ((c : ℕ) : K)) (by simp [hij.ne'])
  have hmem : ∀ m, m ≠ i → m ≠ j → m ≠ k ∧ m ≠ l := by
    intro m hmi hmj
    have h1 := key (Pi.single i ((c : ℕ) : K) + Pi.single m 1)
      (by simp [hij.ne', hmi, hmj])
    simp only [Pi.add_apply] at h1
    constructor
    · rintro rfl
      have hlm : l ≠ m := hkl.ne'
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hlm] at h1
      exact one_ne_zero (by linear_combination h1 - h0 : (1 : K) = 0)
    · rintro rfl
      have hkm : k ≠ m := hkl.ne
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hkm] at h1
      exact one_ne_zero (by linear_combination h0 - h1 : (1 : K) = 0)
  have hk : k = i ∨ k = j := by
    by_contra hc
    simp only [not_or] at hc
    exact (hmem k hc.1 hc.2).1 rfl
  have hl : l = i ∨ l = j := by
    by_contra hc
    simp only [not_or] at hc
    exact (hmem l hc.1 hc.2).2 rfl
  have hki : k = i ∧ l = j := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    · exact absurd hkl (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (hkl.trans hij) (lt_irrefl _)
    · exact absurd hkl (lt_irrefl _)
  obtain ⟨rfl, rfl⟩ := hki
  have hcd : ((c : ℕ) : K) = ((d : ℕ) : K) := by
    simpa [Pi.single_apply, hij.ne'] using h0
  have : c = d := Fin.ext (Nat.cast_injective hcd)
  subst this
  rfl

/-- The number of pairs `i < j` in `Fin n` is `n(n − 1)/2`, in the form `2 · # = n(n − 1)`. -/
theorem two_mul_card_fin_lt_pairs (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) := by
  classical
  rw [Fintype.card_subtype]
  have hswap : #{p : Fin n × Fin n | p.2 < p.1} = #{p : Fin n × Fin n | p.1 < p.2} := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simpa using hp
    · intro p _ q _ h
      simpa using h
    · intro p hp
      exact ⟨p.swap, by simpa using hp, by simp⟩
  have hoff : #{p : Fin n × Fin n | p.1 < p.2} + #{p : Fin n × Fin n | p.2 < p.1} =
      #(univ : Finset (Fin n)).offDiag := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_offDiag]
      exact lt_or_lt_iff_ne
    · exact Finset.disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1 h2
  rw [Finset.offDiag_card, card_univ, Fintype.card_fin, hswap] at hoff
  rw [Nat.mul_sub_one]
  omega

/-- **Example 3.11.12, number of hyperplanes** (p. 330): the Shi arrangement `S_n` has
`n(n − 1)` hyperplanes. -/
@[enumerative_combinatorics "lem_3_11_p330_shi_card"]
theorem card_hyperplanes_shi (n : ℕ) :
    #((shi n).toArrangementOfCharZero K).hyperplanes = n * (n - 1) := by
  classical
  simp only [IntArrangement.toArrangementOfCharZero, IntArrangement.toArrangement]
  rw [Finset.card_image_of_injective _ (shi_hyperplaneOver_injective K), card_univ,
    Fintype.card_prod, Fintype.card_fin, mul_comm, ← two_mul_card_fin_lt_pairs]

/-- The direction of the Shi hyperplane indexed by `((i, j), c)` is `{v : v_i = v_j}`. -/
theorem mem_direction_shi_hyperplaneOver_iff {n : ℕ}
    (q : {p : Fin n × Fin n // p.1 < p.2} × Fin 2) (v : Fin n → K) :
    v ∈ ((shi n).hyperplaneOver K q).direction ↔ v q.1.1.1 = v q.1.1.2 := by
  obtain ⟨x, hx⟩ := (shi n).nonempty_hyperplaneOver K q ((shi n).cast_ne_zero K q)
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hx, mem_shi_hyperplaneOver_iff]
  have hx' := (mem_shi_hyperplaneOver_iff q x).1 hx
  simp only [vadd_eq_add, Pi.add_apply]
  exact ⟨fun h => by linear_combination h - hx', fun h => by linear_combination h + hx'⟩

/-- **Example 3.11.12, rank** (p. 330): `rank(S_n) = n − 1`. -/
@[enumerative_combinatorics "ex_3_11_12"]
theorem rank_shi (n : ℕ) : ((shi n).toArrangementOfCharZero K).rank = n - 1 := by
  classical
  have hdim : ((shi n).toArrangementOfCharZero K).dim = n := by
    change finrank K (⊤ : AffineSubspace K (Fin n → K)).direction = n
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Arrangement.rank, hdim]
  have hlin : ((shi n).toArrangementOfCharZero K).lineality = K ∙ (fun _ => (1 : K)) := by
    ext v
    simp only [Arrangement.lineality, IntArrangement.toArrangementOfCharZero,
      IntArrangement.toArrangement, Submodule.mem_inf, Submodule.mem_finsetInf,
      Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, mem_direction_shi_hyperplaneOver_iff,
      AffineSubspace.direction_top, Submodule.mem_top, Submodule.mem_span_singleton]
    constructor
    · rintro h
      refine ⟨v ⟨0, hn⟩, funext fun i => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · rw [show i = ⟨0, hn⟩ from Fin.ext h0]
      · exact h ⟨⟨(⟨0, hn⟩, i), by simpa [Fin.lt_def] using h0⟩, 0⟩
    · rintro ⟨a, rfl⟩ q
      simp
  rw [Arrangement.rank, hdim, hlin, finrank_span_singleton]
  intro h
  simpa using congrFun h ⟨0, hn⟩

end Shi

/-- The placement of `1, …, n` on the circle `F_p` (p. 331) from a weak ordered partition
`π = (B_1, …, B_m)` of `[n]` (the element `i` lies in the block `B_{π(i)}`; blocks and elements
are numbered from `0`) and a starting point `a`: the blocks are placed clockwise in order, each in
increasing order on consecutive points and followed by one empty point, starting at `a`. The
element `i` lands at `a + #{j : π j < π i} + π i + #{j : π j = π i, j < i}`. -/
def shiPlacement {n m : ℕ} (p : ℕ) (π : Fin n → Fin m) (a : ZMod p) : Fin n → ZMod p :=
  fun i => a + ((#{j | π j < π i} + (π i : ℕ) + #{j | π j = π i ∧ j < i} : ℕ) : ZMod p)

/-! The order `j ≺ i` on `[n]` given by `(π j, j) < (π i, i)` lexicographically: the element `i`
is placed at `a + #{j : j ≺ i} + π i`. -/

section ShiPlacementAux

variable {n m : ℕ} {π : Fin n → Fin m}

/-- The order `≺` is transitive. -/
theorem shiLex_trans {i j k : Fin n} (h1 : π k < π j ∨ (π k = π j ∧ k < j))
    (h2 : π j < π i ∨ (π j = π i ∧ j < i)) : π k < π i ∨ (π k = π i ∧ k < i) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h1.trans_eq h2.1)
  · exact Or.inl (h1.1.trans_lt h2)
  · exact Or.inr ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- The order `≺` is irreflexive. -/
theorem shiLex_irrefl (i : Fin n) : ¬ (π i < π i ∨ (π i = π i ∧ i < i)) := by
  simp

/-- Any two distinct elements are comparable for `≺`. -/
theorem shiLex_total {i j : Fin n} (h : j ≠ i) :
    (π j < π i ∨ (π j = π i ∧ j < i)) ∨ (π i < π j ∨ (π i = π j ∧ i < j)) := by
  rcases lt_trichotomy (π j) (π i) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_gt_of_ne h with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

/-- If `j ≺ i`, then `i` has strictly more `≺`-predecessors than `j`. -/
theorem shiLex_card_add_one_le {i j : Fin n} (h : π j < π i ∨ (π j = π i ∧ j < i)) :
    #{k | π k < π j ∨ (π k = π j ∧ k < j)} + 1 ≤ #{k | π k < π i ∨ (π k = π i ∧ k < i)} := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨j, ?_, ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact shiLex_trans hk h
  · simpa using h
  · simp

/-- The element `i` is placed at `a + o i`, where `o i = #{j : j ≺ i} + π i`. -/
theorem shiPlacement_eq_offset {o : Fin n → ℕ}
    (ho : ∀ i, o i = #{j | π j < π i ∨ (π j = π i ∧ j < i)} + (π i : ℕ)) (p : ℕ) (a : ZMod p)
    (i : Fin n) : shiPlacement p π a i = a + (o i : ZMod p) := by
  have h : #{j | π j < π i ∨ (π j = π i ∧ j < i)} =
      #{j | π j < π i} + #{j | π j = π i ∧ j < i} := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter.2 fun j _ h1 h2 => h1.ne h2.1
  simp only [shiPlacement, ho, h]
  congr 2
  ring

variable {o : Fin n → ℕ} (ho : ∀ i, o i = #{j | π j < π i ∨ (π j = π i ∧ j < i)} + (π i : ℕ))

include ho

/-- If `j ≺ i`, then `o j < o i`. -/
theorem shiOffset_lt_of_lex {i j : Fin n} (h : π j < π i ∨ (π j = π i ∧ j < i)) : o j < o i := by
  have h1 := shiLex_card_add_one_le h
  have h2 : (π j : ℕ) ≤ π i := by
    rcases h with h | h
    · exact (Fin.lt_def.1 h).le
    · rw [h.1]
  rw [ho, ho]
  omega

/-- `j ≺ i` if and only if `o j < o i`. -/
theorem shiOffset_lex_iff (i j : Fin n) : (π j < π i ∨ (π j = π i ∧ j < i)) ↔ o j < o i := by
  refine ⟨shiOffset_lt_of_lex ho, fun h => ?_⟩
  by_contra hl
  have hji : j ≠ i := by
    rintro rfl
    omega
  rcases shiLex_total (π := π) hji with h' | h'
  · exact hl h'
  · have := shiOffset_lt_of_lex ho h'
    omega

/-- The offset `o` is injective. -/
theorem shiOffset_injective : Function.Injective o := by
  intro x y hxy
  by_contra hne
  rcases shiLex_total hne with h | h
  · have := shiOffset_lt_of_lex ho h
    omega
  · have := shiOffset_lt_of_lex ho h
    omega

/-- If `o i = o j + 1`, then `j < i`. -/
theorem shiOffset_lt_of_eq_add_one {i j : Fin n} (h : o i = o j + 1) : j < i := by
  have hji : j ≠ i := by
    rintro rfl
    omega
  rcases shiLex_total (π := π) hji with hl | hl
  · have h1 := shiLex_card_add_one_le hl
    rw [ho, ho] at h
    rcases hl with hl | hl
    · have := Fin.lt_def.1 hl
      omega
    · exact hl.2
  · have := shiOffset_lt_of_lex ho hl
    omega

/-- Every offset satisfies `o i + 2 ≤ n + m`. -/
theorem shiOffset_add_two_le (i : Fin n) : o i + 2 ≤ n + m := by
  have h1 : #{j | π j < π i ∨ (π j = π i ∧ j < i)} ≤ n - 1 := by
    calc #{j | π j < π i ∨ (π j = π i ∧ j < i)} ≤ #(univ.erase i) := by
          refine Finset.card_le_card fun j hj => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
          rintro rfl
          exact shiLex_irrefl j hj
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), card_univ,
          Fintype.card_fin]
  have h2 := (π i).isLt
  have h3 := i.pos
  rw [ho]
  omega

/-- The block index `π i` is `o i` minus the number of elements with smaller offset. -/
theorem shiOffset_val_eq (i : Fin n) : (π i : ℕ) = o i - #{k | o k < o i} := by
  have : #{k | o k < o i} = #{k | π k < π i ∨ (π k = π i ∧ k < i)} := by
    congr 1
    exact Finset.filter_congr fun k _ => (shiOffset_lex_iff ho i k).symm
  rw [this, ho]
  omega

/-- If the element `0` lies in the block `0`, its offset is `0`. -/
theorem shiOffset_eq_zero (hn : 0 < n) (h0 : (π ⟨0, hn⟩ : ℕ) = 0) : o ⟨0, hn⟩ = 0 := by
  rw [ho, h0, add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk
  rcases hk with hk | hk
  · rw [Fin.lt_def, h0] at hk
    omega
  · rw [Fin.lt_def] at hk
    exact Nat.not_lt_zero _ hk.2

end ShiPlacementAux

/-- An injective map `o : [n] → ℕ` takes at most `b − a` values in `[a, b)`. -/
theorem card_filter_mem_Ico_le {n : ℕ} {o : Fin n → ℕ} (hinj : Function.Injective o)
    (a b : ℕ) : #{k | a ≤ o k ∧ o k < b} ≤ b - a := by
  rw [← Nat.card_Ico]
  refine Finset.card_le_card_of_injOn o (fun k hk => ?_) hinj.injOn
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
  simpa using hk

/-- If an injective map `o : [n] → ℕ` takes `b − a` values in `[a, b)`, it takes all of them. -/
theorem exists_eq_of_card_filter_mem_Ico {n : ℕ} {o : Fin n → ℕ}
    (hinj : Function.Injective o) {a b : ℕ} (h : #{k | a ≤ o k ∧ o k < b} = b - a) (u : ℕ)
    (hu1 : a ≤ u) (hu2 : u < b) : ∃ y, o y = u := by
  have himg : (({k | a ≤ o k ∧ o k < b} : Finset (Fin n))).image o = Ico a b := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      simpa using hk
    · rw [Finset.card_image_of_injective _ hinj, h, Nat.card_Ico]
  have hu : u ∈ Ico a b := Finset.mem_Ico.2 ⟨hu1, hu2⟩
  rw [← himg] at hu
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hu
  exact ⟨y, hy⟩

/-- If `o y = o x + 1` forces `x < y`, and `o` takes every value from `o j` to `o i > o j`,
then `j < i`. -/
theorem lt_of_forall_exists_eq_of_adj {n : ℕ} {o : Fin n → ℕ}
    (hadj : ∀ x y, o y = o x + 1 → x < y) (j : Fin n) :
    ∀ (d : ℕ) (i : Fin n), o i = o j + d + 1 → (∀ u, o j ≤ u → u < o i → ∃ y, o y = u) →
      j < i := by
  intro d
  induction d with
  | zero => exact fun i hi _ => hadj j i (by omega)
  | succ d ih =>
    intro i hi hcov
    obtain ⟨y, hy⟩ := hcov (o j + d + 1) (by omega) (by omega)
    have h1 : j < y := ih y (by omega) fun u hu1 hu2 => hcov u hu1 (by omega)
    exact h1.trans (hadj y i (by omega))

/-- Natural numbers below `p` are equal in `ZMod p` iff they are equal. -/
theorem natCast_eq_natCast_iff_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p) :
    (a : ZMod p) = b ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- An injective `o : [n] → [0, p − 1)` satisfies `o i − #{k | o k < o i} < p − n`. -/
theorem sub_card_filter_lt_lt_sub {n p : ℕ} (hp : n < p) {o : Fin n → ℕ}
    (hinj : Function.Injective o) (ho_lt : ∀ i, o i < p) (hne : ∀ i, o i ≠ p - 1) (i : Fin n) :
    o i - #{k | o k < o i} < p - n := by
  have h1 : #{k | o k < o i} + #{k | o i < o k} = n - 1 := by
    rw [← Finset.card_union_of_disjoint]
    · have : (univ.filter fun k => o k < o i) ∪ (univ.filter fun k => o i < o k) =
          univ.erase i := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        exact lt_or_lt_iff_ne.trans hinj.ne_iff
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin]
    · exact Finset.disjoint_filter.2 fun k _ h1 h2 => by omega
  have h2 : #{k | o i < o k} ≤ (p - 1) - (o i + 1) := by
    have : #{k | o i < o k} = #{k | o i + 1 ≤ o k ∧ o k < p - 1} := by
      congr 1
      refine Finset.filter_congr fun k _ => ?_
      have := ho_lt k
      have := hne k
      omega
    rw [this]
    exact card_filter_mem_Ico_le hinj _ _
  have h3 := ho_lt i
  have h4 := hne i
  omega

/-- If `π i = o i − #{k | o k < o i}` for an injective `o` whose consecutive values increase
in `[n]`, then `o j < o i` implies `j ≺ i`. -/
theorem shiLex_of_lt {n m : ℕ} {o : Fin n → ℕ} {π : Fin n → Fin m}
    (hinj : Function.Injective o) (hadj : ∀ x y, o y = o x + 1 → x < y)
    (hπ : ∀ i, (π i : ℕ) = o i - #{k | o k < o i}) {i j : Fin n} (hji : o j < o i) :
    π j < π i ∨ (π j = π i ∧ j < i) := by
  have hs : #{k | o k < o i} = #{k | o k < o j} + #{k | o j ≤ o k ∧ o k < o i} := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    · exact Finset.disjoint_filter.2 fun k _ h1 h2 => by omega
  have hS := card_filter_mem_Ico_le hinj (o j) (o i)
  have hcj : #{k | o k < o j} ≤ o j := by simpa using card_filter_mem_Ico_le hinj 0 (o j)
  have hci : #{k | o k < o i} ≤ o i := by simpa using card_filter_mem_Ico_le hinj 0 (o i)
  have hπi := hπ i
  have hπj := hπ j
  rcases (show (π j : ℕ) ≤ π i by omega).lt_or_eq with h | h
  · exact Or.inl (Fin.lt_def.2 h)
  · refine Or.inr ⟨Fin.ext h, ?_⟩
    have heq : #{k | o j ≤ o k ∧ o k < o i} = o i - o j := by omega
    exact lt_of_forall_exists_eq_of_adj hadj j (o i - o j - 1) i (by omega)
      (exists_eq_of_card_filter_mem_Ico hinj heq)

/-- An injective `o : [n] → [0, p − 1)` whose consecutive values increase in `[n]` is the offset
map of a weak ordered partition into `p − n` blocks. -/
theorem exists_shiOffset_eq {n p : ℕ} (hp : n < p) {o : Fin n → ℕ} (hinj : Function.Injective o)
    (hadj : ∀ x y, o y = o x + 1 → x < y) (ho_lt : ∀ i, o i < p) (hne : ∀ i, o i ≠ p - 1) :
    ∃ π : Fin n → Fin (p - n),
      ∀ i, o i = #{j | π j < π i ∨ (π j = π i ∧ j < i)} + (π i : ℕ) := by
  let π : Fin n → Fin (p - n) := fun i =>
    ⟨o i - #{k | o k < o i}, sub_card_filter_lt_lt_sub hp hinj ho_lt hne i⟩
  have hlex_of_lt : ∀ i j, o j < o i → π j < π i ∨ (π j = π i ∧ j < i) :=
    fun _ _ => shiLex_of_lt hinj hadj fun _ => rfl
  have hlex : ∀ i j, (π j < π i ∨ (π j = π i ∧ j < i)) ↔ o j < o i := by
    intro i j
    refine ⟨fun h => ?_, hlex_of_lt i j⟩
    by_contra hl
    rcases (not_lt.1 hl).lt_or_eq with h' | h'
    · exact shiLex_irrefl i (shiLex_trans (hlex_of_lt j i h') h)
    · rw [hinj h'] at h
      exact shiLex_irrefl j h
  refine ⟨π, fun i => ?_⟩
  rw [Finset.filter_congr fun j _ => hlex i j]
  have : #{k | o k < o i} ≤ o i := by simpa using card_filter_mem_Ico_le hinj 0 (o i)
  simp only [π]
  omega

/-- For `n < p`, the Shi placement lands in the set of `α` with `α_i ≠ α_j, α_j + 1` for
`i < j`. -/
theorem mapsTo_shiPlacement {n p : ℕ} (hn : 0 < n) (hp : n < p) :
    Set.MapsTo (fun x : (Fin n → Fin (p - n)) × ZMod p => shiPlacement p x.1 x.2)
      {x | (x.1 ⟨0, hn⟩ : ℕ) = 0}
      {α | ∀ i j : Fin n, i < j → α i ≠ α j ∧ α i ≠ α j + 1} := by
  have hcast : ∀ a b : ℕ, a < p → b < p → ((a : ZMod p) = b ↔ a = b) :=
    fun _ _ => natCast_eq_natCast_iff_of_lt
  rintro ⟨π, a⟩ - i j hij
  obtain ⟨o, ho⟩ : ∃ o : Fin n → ℕ,
      ∀ i, o i = #{j | π j < π i ∨ (π j = π i ∧ j < i)} + (π i : ℕ) := ⟨_, fun _ => rfl⟩
  have hlt : ∀ i, o i + 1 < p := fun i => by
    have := shiOffset_add_two_le ho i
    omega
  simp only [shiPlacement_eq_offset ho]
  constructor
  · intro h
    rw [add_right_inj, hcast _ _ (by linarith [hlt i]) (by linarith [hlt j])] at h
    exact hij.ne (shiOffset_injective ho h)
  · intro h
    rw [add_assoc, add_right_inj, ← Nat.cast_add_one,
      hcast _ _ (by linarith [hlt i]) (hlt j)] at h
    exact lt_asymm hij (shiOffset_lt_of_eq_add_one ho h)

/-- For `0 < n < p`, the Shi placement is injective on the pairs `(π, a)` with `1 ∈ B_1`. -/
theorem injOn_shiPlacement {n p : ℕ} (hn : 0 < n) (hp : n < p) :
    Set.InjOn (fun x : (Fin n → Fin (p - n)) × ZMod p => shiPlacement p x.1 x.2)
      {x | (x.1 ⟨0, hn⟩ : ℕ) = 0} := by
  have hcast : ∀ a b : ℕ, a < p → b < p → ((a : ZMod p) = b ↔ a = b) :=
    fun _ _ => natCast_eq_natCast_iff_of_lt
  rintro ⟨π, a⟩ hπ ⟨π', a'⟩ hπ' h
  simp only [Set.mem_ofPred_eq] at hπ hπ'
  obtain ⟨o, ho⟩ : ∃ o : Fin n → ℕ,
      ∀ i, o i = #{j | π j < π i ∨ (π j = π i ∧ j < i)} + (π i : ℕ) := ⟨_, fun _ => rfl⟩
  obtain ⟨o', ho'⟩ : ∃ o : Fin n → ℕ,
      ∀ i, o i = #{j | π' j < π' i ∨ (π' j = π' i ∧ j < i)} + (π' i : ℕ) :=
    ⟨_, fun _ => rfl⟩
  have h' : ∀ i, a + (o i : ZMod p) = a' + (o' i : ZMod p) := fun i => by
    simpa only [shiPlacement_eq_offset ho, shiPlacement_eq_offset ho'] using congrFun h i
  obtain rfl : a = a' := by
    simpa [shiOffset_eq_zero ho hn hπ, shiOffset_eq_zero ho' hn hπ'] using h' ⟨0, hn⟩
  have hoo : ∀ i, o i = o' i := fun i => by
    have h1 := shiOffset_add_two_le ho i
    have h2 := shiOffset_add_two_le ho' i
    exact (hcast _ _ (by omega) (by omega)).1 (add_left_cancel (h' i))
  obtain rfl : o = o' := funext hoo
  have : π = π' := funext fun i => Fin.ext (by
    rw [shiOffset_val_eq ho, shiOffset_val_eq ho'])
  rw [this]

/-- For `0 < n < p`, every `α` with `α_i ≠ α_j, α_j + 1` for `i < j` is a Shi placement. -/
theorem surjOn_shiPlacement {n p : ℕ} (hn : 0 < n) (hp : n < p) :
    Set.SurjOn (fun x : (Fin n → Fin (p - n)) × ZMod p => shiPlacement p x.1 x.2)
      {x | (x.1 ⟨0, hn⟩ : ℕ) = 0}
      {α | ∀ i j : Fin n, i < j → α i ≠ α j ∧ α i ≠ α j + 1} := by
  have : NeZero p := ⟨by omega⟩
  intro α hα
  simp only [Set.mem_ofPred_eq] at hα
  set a := α ⟨0, hn⟩ with ha
  set o : Fin n → ℕ := fun i => (α i - a).val with ho_def
  have ho_cast : ∀ i, (o i : ZMod p) = α i - a := fun i => ZMod.natCast_zmod_val _
  have ho0 : o ⟨0, hn⟩ = 0 := by simp [o, a]
  have hinj : Function.Injective o := by
    intro x y hxy
    have hxy' : α x = α y := sub_left_injective <| by
      simpa only [ho_cast] using congrArg (fun t : ℕ => (t : ZMod p)) hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hα x y h).1 hxy'
    · exact (hα y x h).1 hxy'.symm
  have hadj : ∀ x y, o y = o x + 1 → x < y := by
    intro x y hxy
    have hxy' : α y = α x + 1 := by
      have := congrArg (fun t : ℕ => (t : ZMod p)) hxy
      simp only [Nat.cast_add_one, ho_cast] at this
      linear_combination this
    rcases lt_trichotomy x y with h | rfl | h
    · exact h
    · omega
    · exact absurd hxy' (hα y x h).2
  have hne : ∀ i, o i ≠ p - 1 := by
    intro i hi
    have hi0 : (⟨0, hn⟩ : Fin n) < i := by
      refine lt_of_le_of_ne (Fin.le_def.2 (Nat.zero_le _)) fun h => ?_
      rw [← h, ho0] at hi
      omega
    have h0i : α ⟨0, hn⟩ = α i + 1 := by
      have := ho_cast i
      rw [hi, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one] at this
      linear_combination this
    exact (hα _ _ hi0).2 h0i
  obtain ⟨π, ho⟩ := exists_shiOffset_eq hp hinj hadj (fun i => ZMod.val_lt _) hne
  refine ⟨(π, a), ?_, ?_⟩
  · change ((π ⟨0, hn⟩ : Fin (p - n)) : ℕ) = 0
    have := ho ⟨0, hn⟩
    omega
  · funext i
    simp only [shiPlacement_eq_offset ho, ho_cast]
    ring

/-- **The Shi bijection** (p. 331, "easily verified"): for `0 < n < p`, the placement map is a
bijection from the pairs `(π, a)` of a weak ordered partition `π = (B_1, …, B_{p−n})` of `[n]`
with `1 ∈ B_1` and a point `a ∈ F_p` onto the set of `α ∈ F_p^n` with `α_i ≠ α_j` and
`α_i ≠ α_j + 1` for all `i < j`. -/
@[enumerative_combinatorics "lem_3_11_p331_shi_bijection"]
theorem bijOn_shiPlacement {n p : ℕ} (hn : 0 < n) (hp : n < p) :
    Set.BijOn (fun x : (Fin n → Fin (p - n)) × ZMod p => shiPlacement p x.1 x.2)
      {x | (x.1 ⟨0, hn⟩ : ℕ) = 0}
      {α | ∀ i j : Fin n, i < j → α i ≠ α j ∧ α i ≠ α j + 1} :=
  ⟨mapsTo_shiPlacement hn hp, injOn_shiPlacement hn hp, surjOn_shiPlacement hn hp⟩

/-- **Counting weak ordered partitions** (p. 331): there are `m^{n−1}` weak ordered partitions
`(B_1, …, B_m)` of `[n]` (`n ≥ 1`, `m ≥ 1`) with `1 ∈ B_1`. -/
@[enumerative_combinatorics "lem_3_11_p331_card_weak_ordered_partitions"]
theorem card_weakOrderedPartitions {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Nat.card {π : Fin n → Fin m // (π ⟨0, hn⟩ : ℕ) = 0} = m ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let e : {π : Fin (k + 1) → Fin m // (π ⟨0, hn⟩ : ℕ) = 0} ≃ (Fin k → Fin m) :=
    { toFun := fun π => Fin.tail π.1
      invFun := fun f => ⟨Fin.cons ⟨0, hm⟩ f, rfl⟩
      left_inv := fun π => by
        apply Subtype.ext
        have h : (⟨0, hm⟩ : Fin m) = π.1 0 := Fin.ext π.2.symm
        simp only
        rw [h, Fin.cons_self_tail]
      right_inv := fun f => Fin.tail_cons _ _ }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.add_sub_cancel]

/-- Over any field, a point lies on no hyperplane of the Shi arrangement if and only if
`α_i ≠ α_j` and `α_i ≠ α_j + 1` for all `i < j`. -/
theorem shi_complement_eq {L : Type*} [Field L] {n : ℕ}
    (hF : ∀ i, (fun j => ((shi n).α i j : L)) ≠ 0) :
    (Set.univ \ ⋃ H ∈ ((shi n).toArrangement L hF).hyperplanes, (H : Set (Fin n → L))) =
      {α | ∀ i j : Fin n, i < j → α i ≠ α j ∧ α i ≠ α j + 1} := by
  classical
  ext x
  simp only [IntArrangement.toArrangement, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_sdiff, Set.mem_univ, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  constructor
  · intro h i j hij
    refine ⟨fun he => h ⟨_, ⟨⟨⟨(i, j), hij⟩, 0⟩, rfl⟩, ?_⟩,
      fun he => h ⟨_, ⟨⟨⟨(i, j), hij⟩, 1⟩, rfl⟩, ?_⟩⟩
    · rw [SetLike.mem_coe, mem_shi_hyperplaneOver_iff]
      simp [he]
    · rw [SetLike.mem_coe, mem_shi_hyperplaneOver_iff]
      simp [he]
  · rintro h ⟨_, ⟨⟨⟨⟨i, j⟩, hij⟩, c⟩, rfl⟩, hx⟩
    rw [SetLike.mem_coe, mem_shi_hyperplaneOver_iff] at hx
    obtain ⟨h1, h2⟩ := h i j hij
    fin_cases c
    · exact h1 (by simpa [sub_eq_zero] using hx)
    · refine h2 ?_
      simp only at hx
      linear_combination hx

/-- **Theorem 3.11.13** (p. 330): for `n ≥ 1`, the characteristic polynomial of the Shi
arrangement is `χ_{S_n}(x) = x (x − n)^{n−1}` (over any field of characteristic zero). -/
@[enumerative_combinatorics "thm_3_11_13"]
theorem charPoly_shi (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    ((shi n).toArrangementOfCharZero K).charPoly = X * (X - C (n : ℤ)) ^ (n - 1) := by
  classical
  obtain ⟨N, hN⟩ := (shi n).eventually_hasGoodReduction K
  have key : ∀ p : ℕ, p.Prime → N < p → n < p →
      ((shi n).toArrangementOfCharZero K).charPoly.eval (p : ℤ) =
        (X * (X - C (n : ℤ)) ^ (n - 1)).eval (p : ℤ) := by
    intro p hp hNp hnp
    have := Fact.mk hp
    obtain ⟨hF, hD⟩ := hN p hp hNp (ZMod p)
    have h := (shi n).charPoly_eval_card_eq K (ZMod p) hF hD
    have e : ↥{x : (Fin n → Fin (p - n)) × ZMod p | (x.1 ⟨0, hn⟩ : ℕ) = 0} ≃
        {π : Fin n → Fin (p - n) // (π ⟨0, hn⟩ : ℕ) = 0} × ZMod p :=
      Equiv.prodSubtypeFstEquivSubtypeProd
        (p := fun π : Fin n → Fin (p - n) => (π ⟨0, hn⟩ : ℕ) = 0) (β := ZMod p)
    rw [Nat.card_zmod, shi_complement_eq, ← (bijOn_shiPlacement hn hnp).image_eq,
      (bijOn_shiPlacement hn hnp).injOn.ncard_image, ← Nat.card_coe_set_eq,
      Nat.card_congr e, Nat.card_prod, card_weakOrderedPartitions hn (by omega),
      Nat.card_zmod] at h
    rw [h]
    simp only [eval_mul, eval_X, eval_pow, eval_sub, eval_C]
    push_cast [Nat.cast_sub hnp.le]
    ring
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (N + n + b.toNat + 1)
  refine ⟨p, key p hp2 (by omega) (by omega), ?_⟩
  have : (b.toNat : ℤ) < p := by exact_mod_cast (by omega : b.toNat < p)
  linarith [Int.self_le_toNat b]

/-- An arrangement with no hyperplanes has characteristic polynomial `x^{dim A}`. -/
theorem Arrangement.charPoly_eq_X_pow_of_hyperplanes_eq_empty {L V : Type*} [Field L]
    [AddCommGroup V] [Module L V] (A : Arrangement L V) (h : A.hyperplanes = ∅) :
    A.charPoly = X ^ A.dim := by
  have hL : ∀ t : A.L, t = A.bot := by
    rintro ⟨s, hs⟩
    apply Subtype.ext
    have hs' : A.IsCentralSubset ∅ ∧ A.ambient = OrderDual.ofDual s := by
      simpa [Arrangement.flats, h, Arrangement.meet] using hs
    exact hs'.2.symm
  rw [Arrangement.charPoly, Fintype.sum_eq_single A.bot fun t ht => absurd (hL t) ht,
    IncidenceAlgebra.mu_self]
  simp only [map_one, one_mul]
  rfl

/-- The dimension of the Shi arrangement `S_n` is `n`. -/
theorem dim_shi (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ((shi n).toArrangementOfCharZero K).dim = n := by
  change finrank K (⊤ : AffineSubspace K (Fin n → K)).direction = n
  rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

/-- The Shi arrangement `S_0` has characteristic polynomial `1`. -/
theorem charPoly_shi_zero (K : Type*) [Field K] [CharZero K] :
    ((shi 0).toArrangementOfCharZero K).charPoly = 1 := by
  classical
  rw [Arrangement.charPoly_eq_X_pow_of_hyperplanes_eq_empty, dim_shi, pow_zero]
  · simp only [IntArrangement.toArrangementOfCharZero, IntArrangement.toArrangement]
    exact Finset.image_eq_empty.2 (Finset.univ_eq_empty_iff.2
      ⟨fun ⟨⟨⟨i, _⟩, _⟩, _⟩ => i.elim0⟩)

/-- **Corollary 3.11.14, regions** (p. 332): the real Shi arrangement has
`r(S_n) = (n + 1)^{n−1}` regions (also for `n = 0`: one region, and `1 ^ 0 = 1`). -/
@[enumerative_combinatorics "cor_3_11_14a"]
theorem numRegions_shi {n : ℕ} :
    ((shi n).toArrangementOfCharZero ℝ).numRegions = (n + 1) ^ (n - 1) := by
  have h := ((shi n).toArrangementOfCharZero ℝ).numRegions_eq
  rw [dim_shi] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [charPoly_shi_zero] at h
    exact_mod_cast (by simpa using h : _)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [charPoly_shi ℝ hn] at h
  simp only [eval_mul, eval_X, eval_pow, eval_sub, eval_C, Nat.add_sub_cancel] at h
  have hsq : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]
    simp
  have e : (-1 - ((k + 1 : ℕ) : ℤ)) = (-1) * ((k + 1 + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [e, mul_pow] at h
  rw [Nat.add_sub_cancel]
  apply Nat.cast_injective (R := ℤ)
  rw [h]
  push_cast
  linear_combination ((k : ℤ) + 1 + 1) ^ k * hsq

/-- **Corollary 3.11.14, relatively bounded regions** (p. 332): the real Shi arrangement has
`b(S_n) = (n − 1)^{n−1}` relatively bounded regions (also for `n = 0`, with `0 ^ 0 = 1`). -/
@[enumerative_combinatorics "cor_3_11_14b"]
theorem numRelBoundedRegions_shi {n : ℕ} :
    ((shi n).toArrangementOfCharZero ℝ).numRelBoundedRegions = (n - 1) ^ (n - 1) := by
  have h := ((shi n).toArrangementOfCharZero ℝ).numRelBoundedRegions_eq
  rw [rank_shi] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [charPoly_shi_zero] at h
    exact_mod_cast (by simpa using h : _)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [charPoly_shi ℝ hn] at h
  simp only [eval_mul, eval_X, eval_pow, eval_sub, eval_C, Nat.add_sub_cancel] at h
  have hsq : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]
    simp
  have e : (1 - ((k + 1 : ℕ) : ℤ)) = (-1) * (k : ℤ) := by
    push_cast
    ring
  rw [e, mul_pow] at h
  rw [Nat.add_sub_cancel]
  apply Nat.cast_injective (R := ℤ)
  rw [h]
  push_cast
  linear_combination (k : ℤ) ^ k * hsq

end EnumerativeCombinatorics
