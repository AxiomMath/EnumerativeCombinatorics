/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.IncidenceAlgebra.BinomialPoset
public import EnumerativeCombinatorics.Poset.Basic
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusInversion
public import EnumerativeCombinatorics.IncidenceAlgebra.RankSelection
public import EnumerativeCombinatorics.Poset.RankExamples
public import EnumerativeCombinatorics.Poset.Graded

/-!
# An application to permutation enumeration (Section 3.19)

Rank-selected Möbius functions `μ_S` of a binomial poset: they depend only on the length of
the interval, they satisfy the Möbius recursion inside `[s,t]_S`, and their generating
function is given by Lemma 3.19.1 (3.94); for `S = kℙ` it is computed through the Veronese
subposet `P^{(k)}` (Lemma 3.19.2, Corollary 3.19.3). Specialised to the poset `B(q)` of
subspaces over a finite field, this gives the generating function (3.97) of the polynomials
`f_{n,k}(q)` (Proposition 3.19.4) (Stanley, *Enumerative Combinatorics* Vol. 1, Section 3.19,
pp. 371-373).

The values `μ_S(n)` are passed to the generating-function statements as a sequence `m` with a
hypothesis tying `m (ℓ(s,t))` to `μ_S(s,t)`; the set `kℙ = {kn : n ≥ 1}` is
`{j | ∃ n, 0 < n ∧ j = k * n}`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset PowerSeries

section Binomial

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α] {B : ℕ → ℕ}

omit [OrderBot α] in
open Classical in
/-- The Möbius value between two elements of a finite subposet depends only on the elements of
the subposet lying between them. -/
theorem mu_finset_subtype_congr (K : Type*) [Ring K] {A A' : Finset α} {s u : α} (hs : s ∈ A)
    (hu : u ∈ A) (hs' : s ∈ A') (hu' : u ∈ A') (h : ∀ x, s ≤ x → x ≤ u → (x ∈ A ↔ x ∈ A')) :
    IncidenceAlgebra.mu K (⟨s, hs⟩ : A) ⟨u, hu⟩ = IncidenceAlgebra.mu K (⟨s, hs'⟩ : A') ⟨u, hu'⟩ :=
  mu_eq_of_orderIso
    { toFun := fun x => ⟨⟨x.1.1, (h _ x.2.1 x.2.2).1 x.1.2⟩, x.2.1, x.2.2⟩
      invFun := fun x => ⟨⟨x.1.1, (h _ x.2.1 x.2.2).2 x.1.2⟩, x.2.1, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

omit [OrderBot α] in
open Classical in
/-- For `u ∈ [s,t]_S`, the rank-selected interval `[s,u]_S` consists of the elements of `[s,t]_S`
below `u`, so `μ_S(s,u)` is computed inside `[s,t]_S`. -/
theorem rankSelectedMu_eq_mu_rankSelectedInterval (K : Type*) [Ring K] (S : Set ℕ) {s u t : α}
    (hu : u ∈ rankSelectedInterval S s t) (hst : s ≤ t) :
    rankSelectedMu K S s u = IncidenceAlgebra.mu K (α := ↥(rankSelectedInterval S s t))
      ⟨s, left_mem_rankSelectedInterval S hst⟩ ⟨u, hu⟩ := by
  have hsu : s ≤ u := (mem_Icc.1 (mem_filter.1 hu).1).1
  have hut : u ≤ t := (mem_Icc.1 (mem_filter.1 hu).1).2
  rw [rankSelectedMu, dif_pos hsu]
  refine mu_finset_subtype_congr K _ _ _ _ fun x hsx hxu => ?_
  simp only [rankSelectedInterval, mem_filter, mem_Icc] at hu ⊢
  constructor
  · rintro ⟨_, hx | rfl | hx⟩
    · exact ⟨⟨hsx, hxu.trans hut⟩, Or.inl hx⟩
    · exact ⟨⟨hsx, hut⟩, hu.2⟩
    · exact ⟨⟨hsx, hxu.trans hut⟩, Or.inr (Or.inr hx)⟩
  · rintro ⟨_, hx | rfl | hx⟩
    · exact ⟨⟨hsx, hxu⟩, Or.inl hx⟩
    · exact ⟨⟨hsx, hxu⟩, Or.inr (Or.inl (le_antisymm hxu hut))⟩
    · exact ⟨⟨hsx, hxu⟩, Or.inr (Or.inr hx)⟩

omit [OrderBot α] in
open Classical in
/-- The Möbius recursion inside `[s,t]_S` (the statement of `rankSelectedMu_eq_neg_sum`). -/
theorem rankSelectedMu_eq_neg_sum_erase (K : Type*) [Ring K] (S : Set ℕ) {s t : α} (hst : s < t) :
    rankSelectedMu K S s t =
      -∑ u ∈ (rankSelectedInterval S s t).erase t, rankSelectedMu K S s u := by
  rw [rankSelectedMu, dif_pos hst.le, IncidenceAlgebra.mu_apply,
    if_neg (fun h => hst.ne (congrArg Subtype.val h))]
  congr 1
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_Ico] at hx
    exact mem_erase.2 ⟨fun h => hx.2.ne (Subtype.ext h), x.2⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro u hu
    obtain ⟨hut, hu⟩ := mem_erase.1 hu
    have := mem_Icc.1 (mem_filter.1 hu).1
    exact ⟨⟨u, hu⟩,
      mem_Ico.2 ⟨this.1, lt_of_le_of_ne this.2 fun h => hut (congrArg Subtype.val h)⟩, rfl⟩
  · intro x _
    exact (rankSelectedMu_eq_mu_rankSelectedInterval K S x.2 hst.le).symm

omit [OrderBot α] in
/-- `μ_S(s,s) = 1`. -/
theorem rankSelectedMu_self (K : Type*) [Ring K] (S : Set ℕ) (s : α) :
    rankSelectedMu K S s s = 1 := by
  classical
  rw [rankSelectedMu, dif_pos le_rfl, IncidenceAlgebra.mu_self]

/-- In a binomial poset, for `u ∈ [s,t]`: `ℓ(s,u) ≤ ℓ(s,t)`, `u = t` iff `ℓ(s,u) = ℓ(s,t)`, and
`u = s` iff `ℓ(s,u) = 0`. -/
theorem IsBinomialPoset.intervalLength_le_and_eq_iff (hP : IsBinomialPoset α B) {s u t : α}
    (hsu : s ≤ u) (hut : u ≤ t) :
    intervalLength s u ≤ intervalLength s t ∧
      (u = t ↔ intervalLength s u = intervalLength s t) ∧ (u = s ↔ intervalLength s u = 0) := by
  have hadd := hP.intervalLength_add hsu hut
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · rintro rfl
      rw [← hadd, (intervalLength_eq_zero_iff hut).2 rfl, add_zero]
    · exact fun h => (intervalLength_eq_zero_iff hut).1 (by omega)
  · rw [intervalLength_eq_zero_iff hsu]
    exact eq_comm

/-- In a binomial poset, the exact natural-number quotient `B(n) / (B(i) B(n - i))` casts to the
quotient in a field of characteristic zero. -/
theorem IsBinomialPoset.cast_factorial_div (K : Type*) [Field K] [CharZero K]
    (hP : IsBinomialPoset α B) {i n : ℕ} (hi : i ≤ n) :
    ((B n / (B i * B (n - i)) : ℕ) : K) = (B n : K) / (B i * B (n - i)) := by
  obtain ⟨t, ht⟩ := hP.exists_intervalLength_bot_eq n
  have h := hP.card_filter_intervalLength_mul (bot_le : ⊥ ≤ t) (ht ▸ hi)
  rw [ht] at h
  rw [Nat.cast_div (Dvd.intro_left _ h), Nat.cast_mul]
  exact Nat.cast_ne_zero.2 (Nat.mul_pos (hP.factorial_pos i) (hP.factorial_pos (n - i))).ne'

open Classical in
/-- In a binomial poset, `[s,t]_S` without `t` consists of the `u ∈ [s,t]` with
`ℓ(s,u) < ℓ(s,t)` and `ℓ(s,u) ∈ S ∪ {0}`. -/
theorem IsBinomialPoset.erase_rankSelectedInterval_eq_filter (hP : IsBinomialPoset α B)
    (S : Set ℕ) (s t : α) :
    (rankSelectedInterval S s t).erase t = (Icc s t).filter (fun u =>
      intervalLength s u < intervalLength s t ∧
        (intervalLength s u = 0 ∨ intervalLength s u ∈ S)) := by
  ext u
  simp only [mem_erase, rankSelectedInterval, mem_filter]
  constructor
  · rintro ⟨hut, hu, h⟩
    obtain ⟨hle, ht, hs⟩ := hP.intervalLength_le_and_eq_iff (mem_Icc.1 hu).1 (mem_Icc.1 hu).2
    refine ⟨hu, lt_of_le_of_ne hle fun h' => hut (ht.2 h'), ?_⟩
    rcases h with h | h | h
    · exact Or.inl (hs.1 h)
    · exact absurd h hut
    · exact Or.inr h
  · rintro ⟨hu, hlt, h⟩
    obtain ⟨-, ht, hs⟩ := hP.intervalLength_le_and_eq_iff (mem_Icc.1 hu).1 (mem_Icc.1 hu).2
    refine ⟨fun h' => hlt.ne (ht.1 h'), hu, ?_⟩
    rcases h with h | h
    · exact Or.inl (hs.2 h)
    · exact Or.inr (Or.inr h)

open Classical in
/-- The Möbius recursion of `[s,t]_S` in a binomial poset, grouped by rank: if `μ_S(s,u)` is
`g(ℓ(s,u))` for the `u ∈ [s,t]` with `ℓ(s,u) < n = ℓ(s,t)`, then
`μ_S(s,t) = -∑_{i < n, i ∈ S ∪ {0}} (n i)_P g(i)`. -/
theorem IsBinomialPoset.rankSelectedMu_eq_neg_sum_range (K : Type*) [Ring K]
    (hP : IsBinomialPoset α B) (S : Set ℕ) (g : ℕ → K) {s t : α} (hst : s < t) {n : ℕ}
    (hn : intervalLength s t = n)
    (hg : ∀ u, s ≤ u → u ≤ t → intervalLength s u < n →
      rankSelectedMu K S s u = g (intervalLength s u)) :
    rankSelectedMu K S s t = -∑ i ∈ range n,
      if i = 0 ∨ i ∈ S then ((B n / (B i * B (n - i)) : ℕ) : K) * g i else 0 := by
  subst hn
  rw [rankSelectedMu_eq_neg_sum_erase K S hst]
  congr 1
  rw [hP.erase_rankSelectedInterval_eq_filter S s t,
    sum_congr rfl fun u hu => hg u (mem_Icc.1 (mem_filter.1 hu).1).1
      (mem_Icc.1 (mem_filter.1 hu).1).2 (mem_filter.1 hu).2.1,
    ← sum_fiberwise_of_maps_to (g := fun u => intervalLength s u)
      (t := range (intervalLength s t)) fun u hu => mem_range.2 (mem_filter.1 hu).2.1]
  refine sum_congr rfl fun i hi => ?_
  have hin : i < intervalLength s t := mem_range.1 hi
  rw [filter_filter]
  split_ifs with hc
  · have hfil : (Icc s t).filter (fun u => (intervalLength s u < intervalLength s t ∧
        (intervalLength s u = 0 ∨ intervalLength s u ∈ S)) ∧ intervalLength s u = i) =
        (Icc s t).filter (fun u => intervalLength s u = i) :=
      filter_congr fun u _ => ⟨fun h => h.2, fun h => ⟨⟨h ▸ hin, h ▸ hc⟩, h⟩⟩
    rw [hfil, sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, nsmul_eq_mul]
    congr 2
    have h := hP.card_filter_intervalLength_mul hst.le hin.le
    exact (Nat.div_eq_of_eq_mul_left
      (Nat.mul_pos (hP.factorial_pos _) (hP.factorial_pos _)) h.symm).symm
  · refine sum_eq_zero fun u hu => absurd ?_ hc
    obtain ⟨⟨_, h⟩, rfl⟩ := (mem_filter.1 hu).2
    exact h

/-- p. 371: in a binomial poset, `μ_S(s,t)` depends only on the length `ℓ(s,t)` of the
interval `[s,t]`. -/
@[enumerative_combinatorics "lem_3_19_p371_mu_S_depends_n"]
theorem rankSelectedMu_eq_of_intervalLength_eq (K : Type*) [Ring K]
    (hP : IsBinomialPoset α B) (S : Set ℕ) {s t s' t' : α} (hst : s ≤ t) (hst' : s' ≤ t')
    (h : intervalLength s t = intervalLength s' t') :
    rankSelectedMu K S s t = rankSelectedMu K S s' t' := by
  classical
  choose c hc using hP.exists_intervalLength_bot_eq
  suffices H : ∀ n, ∀ s t : α, s ≤ t → intervalLength s t = n →
      rankSelectedMu K S s t = rankSelectedMu K S ⊥ (c n) by
    rw [H _ s t hst rfl, H _ s' t' hst' h.symm]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t hst hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [← (intervalLength_eq_zero_iff hst).1 hn, ← (intervalLength_eq_zero_iff bot_le).1 (hc 0),
        rankSelectedMu_self, rankSelectedMu_self]
    · have hlt : ∀ {a b : α}, a ≤ b → intervalLength a b = n → a < b := fun hab hn' =>
        hab.lt_of_ne fun h => absurd ((intervalLength_eq_zero_iff hab).2 h) (by omega)
      have hrec : ∀ a b : α, a ≤ b → intervalLength a b = n → rankSelectedMu K S a b =
          -∑ i ∈ range n, if i = 0 ∨ i ∈ S then ((B n / (B i * B (n - i)) : ℕ) : K) *
            rankSelectedMu K S ⊥ (c i) else 0 := fun a b hab hn' =>
        hP.rankSelectedMu_eq_neg_sum_range K S _ (hlt hab hn') hn' fun u hau _ hu =>
          ih _ hu a u hau rfl
      rw [hrec s t hst hn, hrec ⊥ (c n) bot_le (hc n)]

omit [OrderBot α] in
open Classical in
/-- The Möbius recursion inside `[s,t]_S` (proof of Lemma 3.19.1): for `s < t`,
`μ_S(s,t) = -∑ μ_S(s,u)` over the `u ∈ [s,t]_S` other than `t`. -/
@[enumerative_combinatorics "lem_3_19_p371_mu_S_rec"]
theorem rankSelectedMu_eq_neg_sum (K : Type*) [Ring K] (S : Set ℕ) {s t : α} (hst : s < t) :
    rankSelectedMu K S s t =
      -∑ u ∈ (rankSelectedInterval S s t).erase t, rankSelectedMu K S s u :=
  rankSelectedMu_eq_neg_sum_erase K S hst

/-- Proof of Lemma 3.19.2: for `k > 0` and `s, t` in the Veronese poset `P^{(k)}`, the length
of `[s,t]` in `P` is `k` times its length in `P^{(k)}`. -/
@[enumerative_combinatorics "lem_3_19_p372_veronese_length"]
theorem intervalLength_val_eq_mul (hP : IsBinomialPoset α B) {k : ℕ} (hk : 0 < k)
    (s t : Veronese α k) :
    intervalLength s.1 t.1 = k * intervalLength s t :=
  hP.intervalLength_val_veronese hk s t

open Classical in
/-- Proof of Lemma 3.19.2: the Möbius function of the Veronese poset `P^{(k)}` at `(s,t)` is
the rank-selected Möbius value `μ_{kℙ}(s,t)` of `P`. -/
@[enumerative_combinatorics "lem_3_19_p372_veronese_mu"]
theorem mu_veronese_eq_rankSelectedMu (K : Type*) [Ring K] (hP : IsBinomialPoset α B) {k : ℕ}
    (s t : Veronese α k) :
    IncidenceAlgebra.mu K s t = rankSelectedMu K {j | ∃ n, 0 < n ∧ j = k * n} s.1 t.1 := by
  by_cases hst : s ≤ t
  · rw [rankSelectedMu, dif_pos (show s.1 ≤ t.1 from hst)]
    have hmem : ∀ x : α, s.1 ≤ x → x ≤ t.1 → (k ∣ intervalLength ⊥ x ↔
        x ∈ rankSelectedInterval {j | ∃ n, 0 < n ∧ j = k * n} s.1 t.1) := by
      intro x hsx hxt
      have hd : k ∣ intervalLength ⊥ x ↔ k ∣ intervalLength s.1 x := by
        rw [← hP.intervalLength_add bot_le hsx]
        exact Nat.dvd_add_right s.2
      simp only [rankSelectedInterval, mem_filter, mem_Icc, Set.mem_ofPred_eq, hsx, hxt, true_and]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := hd.1 h
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · exact Or.inl ((intervalLength_eq_zero_iff hsx).1 (by simpa using hn)).symm
        · exact Or.inr (Or.inr ⟨n, hn0, hn⟩)
      · rintro (rfl | rfl | ⟨n, -, hn⟩)
        · exact s.2
        · exact t.2
        · exact hd.2 ⟨n, hn⟩
    exact mu_eq_of_orderIso
      { toFun := fun x => ⟨⟨x.1.1, (hmem _ x.2.1 x.2.2).1 x.1.2⟩, x.2.1, x.2.2⟩
        invFun := fun x => ⟨⟨x.1.1, (hmem _ x.2.1 x.2.2).2 x.1.2⟩, x.2.1, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  · rw [rankSelectedMu, dif_neg (show ¬ s.1 ≤ t.1 from hst), mu_eq_zero_of_not_le hst]

/-- The coefficients of `expand k (rescale c f)`: the coefficient of `xⁿ` is `c^{n/k} [x^{n/k}] f`
if `k ∣ n`, and `0` otherwise. -/
theorem coeff_expand_rescale {R : Type*} [CommRing R] {k : ℕ} (hk : k ≠ 0) (c : R) (f : R⟦X⟧)
    (n : ℕ) :
    coeff n (expand k hk (rescale c f)) = if k ∣ n then c ^ (n / k) * coeff (n / k) f else 0 := by
  rw [expand_apply, coeff_subst_X_pow hk, Algebra.algebraMap_self, RingHom.id_apply,
    coeff_rescale]

/-- If `μ_S(s,t) = m(ℓ(s,t))` for all `s ≤ t`, then `m(0) = 1`. -/
theorem eq_one_of_rankSelectedMu_eq {K : Type*} [Ring K] (S : Set ℕ) {m : ℕ → K}
    (hm : ∀ s t : α, s ≤ t → rankSelectedMu K S s t = m (intervalLength s t)) : m 0 = 1 := by
  rw [← Veronese.intervalLength_bot_bot (α := α), ← hm ⊥ ⊥ le_rfl, rankSelectedMu_self]

variable {K : Type*} [Field K] [CharZero K]

open Classical in
/-- Lemma 3.19.1, (3.94):
`-∑_{n ≥ 1} μ_S(n) xⁿ/B(n) = (∑_{n ≥ 1} xⁿ/B(n)) (1 + ∑_{n ∈ S} μ_S(n) xⁿ/B(n))`,
with `m n` playing `μ_S(n)` (a term `n = 0 ∈ S` is not counted in the last sum). -/
@[enumerative_combinatorics "lem_3_19_1"]
theorem neg_mk_rankSelectedMu_eq_mul (hP : IsBinomialPoset α B) (S : Set ℕ) (m : ℕ → K)
    (hm : ∀ s t : α, s ≤ t → rankSelectedMu K S s t = m (intervalLength s t)) :
    -(mk fun n => if n = 0 then 0 else m n / B n) =
      (mk fun n => if n = 0 then 0 else ((B n : K))⁻¹) *
        (1 + mk fun n => if 0 < n ∧ n ∈ S then m n / B n else 0) := by
  classical
  have hB0 : B 0 = 1 := hP.factorial_zero_and_one.1
  have hm0 : m 0 = 1 := eq_one_of_rankSelectedMu_eq S hm
  have hrec : ∀ n, 0 < n → m n = -∑ i ∈ range n,
      if i = 0 ∨ i ∈ S then (B n : K) / (B i * B (n - i)) * m i else 0 := by
    intro n hn
    obtain ⟨t, ht⟩ := hP.exists_intervalLength_bot_eq n
    have hlt : ⊥ < t :=
      bot_le.lt_of_ne fun h => absurd ((intervalLength_eq_zero_iff bot_le).2 h) (by omega)
    have h := hP.rankSelectedMu_eq_neg_sum_range K S m hlt ht fun u hu _ _ => hm ⊥ u hu
    rw [hm ⊥ t hlt.le, ht] at h
    rw [h]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    split_ifs
    · rw [hP.cast_factorial_div K (mem_range.1 hi).le]
    · rfl
  ext n
  rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (1 + mk fun n => if 0 < n ∧ n ∈ S then m n / B n else 0) *
      coeff j (mk fun n => if n = 0 then 0 else ((B n : K))⁻¹)), sum_range_succ]
  simp only [map_neg, coeff_mk, map_add, coeff_one, Nat.sub_self, if_true, mul_zero, add_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [if_neg hn.ne', hrec n hn, neg_div, neg_neg, sum_div]
    refine sum_congr rfl fun i hi => ?_
    have hi : i < n := mem_range.1 hi
    have hB : ∀ j, (B j : K) ≠ 0 := fun j => Nat.cast_ne_zero.2 (hP.factorial_pos j).ne'
    rw [if_neg (by omega : n - i ≠ 0)]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [true_or, if_true, hm0, hB0, Nat.cast_one, lt_irrefl, false_and, if_false,
        add_zero, Nat.sub_zero, one_mul, mul_one]
      field_simp [hB n]
    · by_cases hS : i ∈ S
      · simp only [hS, or_true, if_true, hi0, true_and, hi0.ne', if_false, zero_add]
        field_simp [hB n, hB i, hB (n - i)]
      · simp [hS, hi0.ne']

/-- Lemma 3.19.2, (3.95): for `S = kℙ`,
`1 + ∑_{n ∈ S} μ_S(n) xⁿ/B(n) = (∑_{n ≥ 0} x^{kn}/B(kn))⁻¹`. -/
@[enumerative_combinatorics "lem_3_19_2"]
theorem one_add_mk_rankSelectedMu_eq_inv (hP : IsBinomialPoset α B) {k : ℕ} (hk : 0 < k)
    (m : ℕ → K)
    (hm : ∀ s t : α, s ≤ t →
      rankSelectedMu K {j | ∃ n, 0 < n ∧ j = k * n} s t = m (intervalLength s t)) :
    1 + (mk fun n => if 0 < n ∧ k ∣ n then m n / B n else 0) =
      (mk fun n => if k ∣ n then ((B n : K))⁻¹ else 0)⁻¹ := by
  classical
  have hk' : k ≠ 0 := hk.ne'
  have hB : ∀ n, (B n : K) ≠ 0 := fun n => Nat.cast_ne_zero.2 (hP.factorial_pos n).ne'
  have hB0 : B 0 = 1 := hP.factorial_zero_and_one.1
  have hm0 : m 0 = 1 := eq_one_of_rankSelectedMu_eq _ hm
  have hV := hP.veronese hk
  set Bk : ℕ → ℕ := fun n => B (k * n) / B k ^ n with hBk
  have hBk_cast : ∀ j, (Bk j : K) = B (k * j) / (B k : K) ^ j := fun j => by
    rw [hBk, Nat.cast_div (hP.pow_dvd_factorial_mul k j)
      (by exact_mod_cast pow_ne_zero j (hB k)), Nat.cast_pow]
  have hBk0 : ∀ j, (Bk j : K) ≠ 0 := fun j => Nat.cast_ne_zero.2 (hV.factorial_pos j).ne'
  set F := factorialSeries K Bk with hF
  have hF0 : constantCoeff F ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hF, factorialSeries, coeff_mk]
    exact inv_ne_zero (hBk0 0)
  have hcoeff : ∀ j, coeff j F⁻¹ = m (k * j) / Bk j := by
    intro j
    obtain ⟨t, ht⟩ := hV.exists_intervalLength_bot_eq j
    have h1 := hV.mu_eq_mul_coeff_inv K (bot_le : ⊥ ≤ t)
    rw [mu_veronese_eq_rankSelectedMu K hP, hm (⊥ : Veronese α k).1 t.1 bot_le,
      intervalLength_val_eq_mul hP hk, ht] at h1
    rw [h1, mul_div_cancel_left₀ _ (hBk0 j)]
  have hφ : (mk fun n => if k ∣ n then ((B n : K))⁻¹ else 0) =
      expand k hk' (rescale (B k : K)⁻¹ F) := by
    ext n
    rw [coeff_mk, coeff_expand_rescale]
    split_ifs with h
    · obtain ⟨j, rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ hk, hF, factorialSeries, coeff_mk, hBk_cast, inv_div,
        inv_pow, mul_div, inv_mul_cancel₀ (pow_ne_zero _ (hB k)), one_div]
    · rfl
  have hψ : 1 + (mk fun n => if 0 < n ∧ k ∣ n then m n / B n else 0) =
      expand k hk' (rescale (B k : K)⁻¹ F⁻¹) := by
    ext n
    rw [map_add, coeff_one, coeff_mk, coeff_expand_rescale]
    by_cases h : k ∣ n
    · obtain ⟨j, rfl⟩ := h
      rw [if_pos (dvd_mul_right k j), Nat.mul_div_cancel_left _ hk, hcoeff, hBk_cast]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [hm0, hB0]
      · have hkj : 0 < k * j := Nat.mul_pos hk hj
        simp only [hkj.ne', if_false, hkj, dvd_mul_right, and_self, if_true, zero_add]
        rw [div_div_eq_mul_div, inv_pow, mul_div_assoc, ← mul_assoc, mul_comm _ (m (k * j)),
          mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hB k)), mul_one_div]
    · have hn : n ≠ 0 := fun h0 => h (h0 ▸ dvd_zero k)
      simp [h, hn]
  have hG0 : constantCoeff (expand k hk' (rescale (B k : K)⁻¹ F)) ≠ 0 := by
    rwa [← coeff_zero_eq_constantCoeff_apply, coeff_expand_rescale, if_pos (dvd_zero k),
      Nat.zero_div, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply]
  rw [hψ, hφ, eq_inv_iff_mul_eq_one hG0, ← map_mul, ← map_mul, mul_comm,
    PowerSeries.mul_inv_cancel F hF0, map_one, map_one]

/-- Corollary 3.19.3: for `S = kℙ`,
`-∑_{n ≥ 1} μ_S(n) xⁿ/B(n) = (∑_{n ≥ 1} xⁿ/B(n)) (∑_{n ≥ 0} x^{kn}/B(kn))⁻¹`. -/
@[enumerative_combinatorics "cor_3_19_3"]
theorem neg_mk_rankSelectedMu_eq_mul_inv (hP : IsBinomialPoset α B) {k : ℕ} (hk : 0 < k)
    (m : ℕ → K)
    (hm : ∀ s t : α, s ≤ t →
      rankSelectedMu K {j | ∃ n, 0 < n ∧ j = k * n} s t = m (intervalLength s t)) :
    -(mk fun n => if n = 0 then 0 else m n / B n) =
      (mk fun n => if n = 0 then 0 else ((B n : K))⁻¹) *
        (mk fun n => if k ∣ n then ((B n : K))⁻¹ else 0)⁻¹ := by
  classical
  rw [neg_mk_rankSelectedMu_eq_mul hP _ m hm, ← one_add_mk_rankSelectedMu_eq_inv hP hk m hm]
  congr 3
  funext n
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨hn, j, -, rfl⟩
    exact ⟨hn, dvd_mul_right k j⟩
  · rintro ⟨hn, j, rfl⟩
    exact ⟨hn, j, Nat.pos_of_mul_pos_left hn, rfl⟩

end Binomial

section HatIso

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

omit [LocallyFiniteOrder α] in
/-- For `p ∈ [s,t]`, the rank of `p` in the poset `[s,t]` is `ℓ(s,p)`. -/
theorem posetRank_Icc_eq_intervalLength {s t : α} (p : Set.Icc s t) :
    posetRank p = intervalLength s (p : α) := by
  let e : Set.Iic p ≃o Set.Icc s (p : α) :=
    { toFun := fun q => ⟨q.1.1, q.1.2.1, q.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1, x.2.2.trans p.2.2⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [intervalLength, posetLength, ← Order.krullDim_eq_of_orderIso e,
    ← Order.height_eq_krullDim_Iic, WithBot.unbotD_coe, posetRank]

omit [LocallyFiniteOrder α] in
/-- Under an order isomorphism `e : [s,t] ≃o L`, the rank of `e(p)` is `ℓ(s,p)`. -/
theorem posetRank_orderIso_Icc {L : Type*} [PartialOrder L] {s t : α} (e : Set.Icc s t ≃o L)
    (p : Set.Icc s t) : posetRank (e p) = intervalLength s (p : α) := by
  rw [posetRank_orderIso, posetRank_Icc_eq_intervalLength]

omit [LocallyFiniteOrder α] in
/-- If `[s,t]` is isomorphic to a graded poset, then `ℓ(s,·)` is strictly monotone on `[s,t]`. -/
theorem intervalLength_lt_of_orderIso {L : Type*} [PartialOrder L] [Finite L] {m : ℕ}
    (hL : IsGradedOfRank L m) {s t : α} (e : Set.Icc s t ≃o L) {p q : Set.Icc s t} (h : p < q) :
    intervalLength s (p : α) < intervalLength s (q : α) := by
  rw [← posetRank_orderIso_Icc e, ← posetRank_orderIso_Icc e]
  exact posetRank_lt_posetRank_of_isGradedOfRank L hL (e.lt_iff_lt.2 h)

omit [LocallyFiniteOrder α] in
/-- Under an order isomorphism `e : [s,t] ≃o L`, `e(p) ∈ L_T` iff `ℓ(s,p) ∈ T`. -/
theorem orderIso_mem_rankSelected_iff {L : Type*} [PartialOrder L] [Fintype L] {s t : α}
    (e : Set.Icc s t ≃o L) (T : Finset ℕ) (p : Set.Icc s t) :
    e p ∈ rankSelected L T ↔ intervalLength s (p : α) ∈ T := by
  simp [rankSelected, posetRank_orderIso_Icc]

open Classical in
/-- An element `a ≠ s, t` of `[s,t]_S` is sent by `e : [s,t] ≃o L` into `L_T`,
`T = S ∩ [ℓ(s,t) - 1]`. -/
theorem mem_rankSelected_of_mem_rankSelectedInterval {L : Type*} [PartialOrder L] [Fintype L]
    {m : ℕ} (hL : IsGradedOfRank L m) (S : Set ℕ) {s t a : α} (hst : s ≤ t)
    (e : Set.Icc s t ≃o L) (ha : a ∈ rankSelectedInterval S s t) (has : a ≠ s) (hat : a ≠ t) :
    e ⟨a, mem_Icc.1 (mem_filter.1 ha).1⟩ ∈
      rankSelected L ((Icc 1 (intervalLength s t - 1)).filter (· ∈ S)) := by
  obtain ⟨hsa, hat'⟩ := mem_Icc.1 (mem_filter.1 ha).1
  have hS : intervalLength s a ∈ S := by
    rcases (mem_filter.1 ha).2 with h | h | h
    exacts [absurd h has, absurd h hat, h]
  have hss : intervalLength s s = 0 := (intervalLength_eq_zero_iff le_rfl).2 rfl
  have hlo : intervalLength s s < intervalLength s a :=
    intervalLength_lt_of_orderIso hL e (p := ⟨s, le_rfl, hst⟩) (q := ⟨a, hsa, hat'⟩)
      (lt_of_le_of_ne hsa fun h => has (congrArg Subtype.val h).symm)
  have hhi : intervalLength s a < intervalLength s t :=
    intervalLength_lt_of_orderIso hL e (p := ⟨a, hsa, hat'⟩) (q := ⟨t, hst, le_rfl⟩)
      (lt_of_le_of_ne hat' fun h => hat (congrArg Subtype.val h))
  have hmem : intervalLength s a ∈ Icc 1 (intervalLength s t - 1) :=
    mem_Icc.2 ⟨by omega, by omega⟩
  exact (orderIso_mem_rankSelected_iff e _ ⟨a, hsa, hat'⟩).2 (mem_filter.2 ⟨hmem, hS⟩)

open Classical in
/-- Conversely, `e⁻¹` sends `L_T`, `T = S ∩ [ℓ(s,t) - 1]`, into `[s,t]_S ∖ {s, t}`. -/
theorem mem_rankSelectedInterval_of_mem_rankSelected {L : Type*} [PartialOrder L] [Fintype L]
    (S : Set ℕ) {s t : α} (e : Set.Icc s t ≃o L) {r : L}
    (hr : r ∈ rankSelected L ((Icc 1 (intervalLength s t - 1)).filter (· ∈ S))) :
    (e.symm r : α) ∈ rankSelectedInterval S s t ∧ (e.symm r : α) ≠ s ∧ (e.symm r : α) ≠ t := by
  have hp : intervalLength s (e.symm r : α) ∈ (Icc 1 (intervalLength s t - 1)).filter (· ∈ S) :=
    (orderIso_mem_rankSelected_iff e _ _).1 (by rwa [e.apply_symm_apply])
  obtain ⟨hpI, hpS⟩ := mem_filter.1 hp
  obtain ⟨h1, h2⟩ := mem_Icc.1 hpI
  refine ⟨mem_filter.2 ⟨mem_Icc.2 (e.symm r).2, Or.inr (Or.inr hpS)⟩, fun h => ?_, fun h => ?_⟩
  · rw [h, (intervalLength_eq_zero_iff le_rfl).2 rfl] at h1
    omega
  · rw [h] at h1 h2
    omega

open Classical in
/-- Given `e : [s,t] ≃o L`, the map `[s,t]_S → L̂_T`, `T = S ∩ [ℓ(s,t) - 1]`, sending `s` to `0̂`,
`t` to `1̂` and any other `a` to `e(a)`. -/
noncomputable def rankSelectedIntervalToHat {L : Type*} [PartialOrder L] [Fintype L]
    [DecidableEq L] (S : Set ℕ) {s t : α} (e : Set.Icc s t ≃o L)
    (a : rankSelectedInterval S s t) :
    Hat (rankSelected L ((Icc 1 (intervalLength s t - 1)).filter (· ∈ S))) :=
  if a.1 = s then ⊥ else if a.1 = t then ⊤ else
    if h : e ⟨a.1, mem_Icc.1 (mem_filter.1 a.2).1⟩ ∈
      rankSelected L ((Icc 1 (intervalLength s t - 1)).filter (· ∈ S)) then
    Hat.embed _ ⟨_, h⟩ else ⊥

open Classical in
/-- `rankSelectedIntervalToHat` sends `s` to `0̂`. -/
theorem rankSelectedIntervalToHat_left {L : Type*} [PartialOrder L] [Fintype L] [DecidableEq L]
    (S : Set ℕ) {s t : α} (hst : s ≤ t) (e : Set.Icc s t ≃o L) :
    rankSelectedIntervalToHat S e ⟨s, left_mem_rankSelectedInterval S hst⟩ = ⊥ := by
  simp only [rankSelectedIntervalToHat, if_true]

open Classical in
/-- `rankSelectedIntervalToHat` sends `t` to `1̂`. -/
theorem rankSelectedIntervalToHat_right {L : Type*} [PartialOrder L] [Fintype L] [DecidableEq L]
    (S : Set ℕ) {s t : α} (hst : s < t) (e : Set.Icc s t ≃o L) :
    rankSelectedIntervalToHat S e ⟨t, right_mem_rankSelectedInterval S hst.le⟩ = ⊤ := by
  simp only [rankSelectedIntervalToHat, if_neg hst.ne', if_true]

open Classical in
/-- `rankSelectedIntervalToHat` sends `s` to `0̂`, `t` to `1̂`, and any other `a` into `L_T`. -/
theorem rankSelectedIntervalToHat_cases {L : Type*} [PartialOrder L] [Fintype L] [DecidableEq L]
    {m : ℕ} (hL : IsGradedOfRank L m) (S : Set ℕ) {s t : α} (hst : s ≤ t) (e : Set.Icc s t ≃o L)
    (a : rankSelectedInterval S s t) :
    (a.1 = s ∧ rankSelectedIntervalToHat S e a = ⊥) ∨
      (a.1 = t ∧ rankSelectedIntervalToHat S e a = ⊤) ∨
      (a.1 ≠ s ∧ a.1 ≠ t ∧ ∃ h : e ⟨a.1, mem_Icc.1 (mem_filter.1 a.2).1⟩ ∈
        rankSelected L ((Icc 1 (intervalLength s t - 1)).filter (· ∈ S)),
        rankSelectedIntervalToHat S e a = Hat.embed _ ⟨_, h⟩) := by
  by_cases h1 : a.1 = s
  · exact Or.inl ⟨h1, by simp only [rankSelectedIntervalToHat, if_pos h1]⟩
  by_cases h2 : a.1 = t
  · exact Or.inr (Or.inl ⟨h2, by simp only [rankSelectedIntervalToHat, if_neg h1, if_pos h2]⟩)
  have h := mem_rankSelected_of_mem_rankSelectedInterval hL S hst e a.2 h1 h2
  exact Or.inr (Or.inr ⟨h1, h2, h,
    by simp only [rankSelectedIntervalToHat, if_neg h1, if_neg h2, dif_pos h]⟩)

open Classical in
/-- `rankSelectedIntervalToHat` is an order embedding. -/
theorem rankSelectedIntervalToHat_le_iff {L : Type*} [PartialOrder L] [Fintype L] [DecidableEq L]
    {m : ℕ} (hL : IsGradedOfRank L m) (S : Set ℕ) {s t : α} (hst : s < t) (e : Set.Icc s t ≃o L)
    (a b : rankSelectedInterval S s t) :
    rankSelectedIntervalToHat S e a ≤ rankSelectedIntervalToHat S e b ↔ a ≤ b := by
  have hsa : s ≤ a.1 := (mem_Icc.1 (mem_filter.1 a.2).1).1
  have hat : a.1 ≤ t := (mem_Icc.1 (mem_filter.1 a.2).1).2
  have hsb : s ≤ b.1 := (mem_Icc.1 (mem_filter.1 b.2).1).1
  have hbt : b.1 ≤ t := (mem_Icc.1 (mem_filter.1 b.2).1).2
  change _ ↔ a.1 ≤ b.1
  rcases rankSelectedIntervalToHat_cases hL S hst.le e a with
    ⟨ha, ha'⟩ | ⟨ha, ha'⟩ | ⟨ha1, ha2, hamem, ha'⟩ <;>
  rcases rankSelectedIntervalToHat_cases hL S hst.le e b with
    ⟨hb, hb'⟩ | ⟨hb, hb'⟩ | ⟨hb1, hb2, hbmem, hb'⟩ <;> rw [ha', hb']
  · exact iff_of_true bot_le (ha.trans_le hsb)
  · exact iff_of_true bot_le (ha.trans_le hsb)
  · exact iff_of_true bot_le (ha.trans_le hsb)
  · refine iff_of_false (fun h => Hat.bot_ne_top (le_antisymm h bot_le).symm) ?_
    rw [ha, hb]
    exact hst.not_ge
  · exact iff_of_true le_rfl (by rw [ha, hb])
  · exact iff_of_false (Hat.embed_lt_top _).not_ge fun h =>
      hb2 (le_antisymm hbt (ha.symm.trans_le h))
  · exact iff_of_false (Hat.bot_lt_embed _).not_ge fun h =>
      ha1 (le_antisymm (h.trans_eq hb) hsa)
  · exact iff_of_true le_top (hat.trans_eq hb.symm)
  · rw [Hat.embed_le_embed, Subtype.mk_le_mk, e.le_iff_le]
    rfl

open Classical in
/-- `rankSelectedIntervalToHat` is surjective. -/
theorem rankSelectedIntervalToHat_surjective {L : Type*} [PartialOrder L] [Fintype L]
    [DecidableEq L] {m : ℕ} (hL : IsGradedOfRank L m) (S : Set ℕ) {s t : α} (hst : s < t)
    (e : Set.Icc s t ≃o L) : Function.Surjective (rankSelectedIntervalToHat S e) := by
  intro y
  rcases Hat.eq_bot_or_eq_top_or_exists_eq_embed y with rfl | rfl | ⟨r, rfl⟩
  · exact ⟨_, rankSelectedIntervalToHat_left S hst.le e⟩
  · exact ⟨_, rankSelectedIntervalToHat_right S hst e⟩
  · obtain ⟨hpA, hps, hpt⟩ := mem_rankSelectedInterval_of_mem_rankSelected S e r.2
    refine ⟨⟨_, hpA⟩, ?_⟩
    have hmem := mem_rankSelected_of_mem_rankSelectedInterval hL S hst.le e hpA hps hpt
    simp only [rankSelectedIntervalToHat, if_neg hps, if_neg hpt, dif_pos hmem]
    congr 1
    exact Subtype.ext (e.apply_symm_apply r.1)

open Classical in
/-- If `s < t` and `[s,t]` is isomorphic to a finite poset `L` graded of some rank, then
`μ_S(s,t)` is the Möbius value `μ(0̂,1̂)` of `L̂_T`, `T = S ∩ [ℓ(s,t) - 1]`. -/
theorem rankSelectedMu_eq_mu_hat_rankSelected {L : Type*} [PartialOrder L] [Fintype L]
    [DecidableEq L] {m : ℕ} (hL : IsGradedOfRank L m) (S : Set ℕ) {s t : α} (hst : s < t)
    (e : Set.Icc s t ≃o L) :
    rankSelectedMu ℤ S s t = IncidenceAlgebra.mu ℤ
      (⊥ : Hat (rankSelected L ((Icc 1 (intervalLength s t - 1)).filter (· ∈ S)))) ⊤ := by
  let Ψ := RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff _ (rankSelectedIntervalToHat_le_iff hL S hst e))
    (rankSelectedIntervalToHat_surjective hL S hst e)
  have h1 : Ψ ⟨s, left_mem_rankSelectedInterval S hst.le⟩ = ⊥ :=
    rankSelectedIntervalToHat_left S hst.le e
  have h2 : Ψ ⟨t, right_mem_rankSelectedInterval S hst.le⟩ = ⊤ :=
    rankSelectedIntervalToHat_right S hst e
  rw [rankSelectedMu, dif_pos hst.le, ← mu_orderIso_apply Ψ, h1, h2]

end HatIso

section Subspaces

variable (F : Type*) [Field F] [Fintype F]

open Classical in
/-- p. 372 (from Theorem 3.13.3): in `B(q)`, `q = #F`, for an `n`-interval `[s,t]` with
`n ≥ 1` and `T = S ∩ [n-1]`, `(-1)^{#T + 1} μ_S(s,t) = ∑_{w ∈ 𝔖_n, D(w) = T} q^{inv(w)}`. -/
@[enumerative_combinatorics "lem_3_19_p372_Bq_mu"]
theorem neg_one_pow_mul_rankSelectedMu_finDimSubspace (S : Set ℕ) {s t : FinDimSubspace F}
    (hst : s ≤ t) {n : ℕ} (hn : intervalLength s t = n) (hn1 : 1 ≤ n) :
    (-1) ^ (#((Icc 1 (n - 1)).filter (· ∈ S)) + 1) * rankSelectedMu ℤ S s t =
      ∑ w ∈ (univ : Finset (Equiv.Perm (Fin n))).filter
          (fun w : Equiv.Perm (Fin n) => descentSet ⇑w = (Icc 1 (n - 1)).filter (· ∈ S)),
        (Fintype.card F : ℤ) ^ numInversions ⇑w := by
  classical
  subst hn
  obtain ⟨e⟩ := FinDimSubspace.nonempty_orderIso_Icc hst
  have hlt : s < t :=
    hst.lt_of_ne fun h => absurd ((intervalLength_eq_zero_iff hst).2 h) (by omega)
  have hTsub : (Icc 1 (intervalLength s t - 1)).filter (· ∈ S) ⊆ Icc 1 (intervalLength s t - 1) :=
    filter_subset _ _
  have hTrange : Icc 1 (intervalLength s t - 1) ⊆ range (intervalLength s t + 1) := fun i hi => by
    rw [mem_Icc] at hi
    rw [mem_range]
    omega
  rw [← flagH_submodule_eq_sum F hTsub,
    flagH_eq_neg_one_pow_mul_mu _ (isGradedOfRank_submodule F _) (hTsub.trans hTrange),
    rankSelectedMu_eq_mu_hat_rankSelected (isGradedOfRank_submodule F _) S hlt e, pow_succ]
  ring

open Classical in
/-- In `B(q)`, `q = #F`, for `S = kℙ` and an `n`-interval `[s,t]` with `n ≥ 1`:
`μ_S(s,t) = -(-1)^{⌊(n-1)/k⌋} f_{n,k}(q)`. -/
theorem rankSelectedMu_finDimSubspace_eq_neg_periodicDescentInvPoly {k : ℕ}
    {s t : FinDimSubspace F} (hst : s ≤ t) (hpos : 0 < intervalLength s t) :
    rankSelectedMu ℚ {j | ∃ n, 0 < n ∧ j = k * n} s t =
      -((-1) ^ ((intervalLength s t - 1) / k) *
        Polynomial.aeval (Fintype.card F : ℚ) (periodicDescentInvPoly (intervalLength s t) k)) := by
  set S : Set ℕ := {j | ∃ n, 0 < n ∧ j = k * n} with hS
  set n := intervalLength s t with hn
  have key := neg_one_pow_mul_rankSelectedMu_finDimSubspace F S hst hn.symm hpos
  have hT : (Icc 1 (n - 1)).filter (· ∈ S) = (Icc 1 (n - 1)).filter (k ∣ ·) := by
    refine filter_congr fun i hi => ?_
    have hi : 0 < i := (mem_Icc.1 hi).1
    constructor
    · rintro ⟨j, -, rfl⟩
      exact dvd_mul_right k j
    · rintro ⟨j, rfl⟩
      exact ⟨j, Nat.pos_of_mul_pos_left hi, rfl⟩
  have hcard : #((Icc 1 (n - 1)).filter (k ∣ ·)) = (n - 1) / k := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    rfl
  rw [hT, hcard] at key
  have hcast : rankSelectedMu ℚ S s t = (rankSelectedMu ℤ S s t : ℚ) := by
    rw [rankSelectedMu, rankSelectedMu, dif_pos hst, dif_pos hst, mu_intCast]
  have haeval : Polynomial.aeval (Fintype.card F : ℚ) (periodicDescentInvPoly n k) =
      ((∑ w ∈ (univ : Finset (Equiv.Perm (Fin n))).filter
        (fun w : Equiv.Perm (Fin n) => descentSet ⇑w = (Icc 1 (n - 1)).filter (k ∣ ·)),
          (Fintype.card F : ℤ) ^ numInversions ⇑w : ℤ) : ℚ) := by
    simp [periodicDescentInvPoly, map_sum]
  have hsq : ((-1 : ℚ) ^ ((n - 1) / k)) * (-1) ^ ((n - 1) / k) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hcast, haeval, ← key]
  push_cast
  linear_combination (-(rankSelectedMu ℤ S s t : ℚ)) * hsq

/-- Proposition 3.19.4, (3.97), at `q = #F`:
`∑_{n ≥ 1} (-1)^{⌊(n-1)/k⌋} f_{n,k}(q) xⁿ/(n)! =
(∑_{n ≥ 1} xⁿ/(n)!) (∑_{n ≥ 0} x^{kn}/(kn)!)⁻¹`. -/
@[enumerative_combinatorics "prop_3_19_4"]
theorem mk_periodicDescentInvPoly_eq_mul_inv {k : ℕ} (hk : 0 < k) :
    (mk fun n => if n = 0 then 0 else
        (-1) ^ ((n - 1) / k) *
          Polynomial.aeval (Fintype.card F : ℚ) (periodicDescentInvPoly n k) /
            (qFactorial ℚ n).eval (Fintype.card F : ℚ)) =
      (mk fun n => if n = 0 then 0 else ((qFactorial ℚ n).eval (Fintype.card F : ℚ))⁻¹) *
        (mk fun n => if k ∣ n then ((qFactorial ℚ n).eval (Fintype.card F : ℚ))⁻¹ else 0)⁻¹ := by
  classical
  set q : ℕ := Fintype.card F with hq
  set B : ℕ → ℕ := fun n => (qFactorial ℕ n).eval q with hBdef
  have hP : IsBinomialPoset (FinDimSubspace F) B := FinDimSubspace.isBinomialPoset
  have hB : ∀ n, ((B n : ℕ) : ℚ) = (qFactorial ℚ n).eval (q : ℚ) := fun n => by
    simp [hBdef, qFactorial, qNat, Polynomial.eval_prod, Polynomial.eval_finsetSum]
  set S : Set ℕ := {j | ∃ n, 0 < n ∧ j = k * n} with hS
  set m : ℕ → ℚ := fun n => if n = 0 then 1 else
    -((-1) ^ ((n - 1) / k) * Polynomial.aeval (q : ℚ) (periodicDescentInvPoly n k)) with hmdef
  have hm : ∀ s t : FinDimSubspace F, s ≤ t → rankSelectedMu ℚ S s t = m (intervalLength s t) := by
    intro s t hst
    rcases Nat.eq_zero_or_pos (intervalLength s t) with h0 | hpos
    · rw [h0, ← (intervalLength_eq_zero_iff hst).1 h0, rankSelectedMu_self]
      simp [hmdef]
    · simp only [hmdef, hpos.ne', if_false]
      exact rankSelectedMu_finDimSubspace_eq_neg_periodicDescentInvPoly F hst hpos
  have h := neg_mk_rankSelectedMu_eq_mul_inv (K := ℚ) hP hk m hm
  simp only [hB] at h
  rw [← h]
  ext n
  simp only [map_neg, coeff_mk]
  split_ifs with hn
  · simp
  · simp only [hmdef, hn, if_false]
    ring

end Subspaces

end EnumerativeCombinatorics
