/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Eulerian.Basic
public import EnumerativeCombinatorics.IncidenceAlgebra.MoebiusInversion
public import EnumerativeCombinatorics.IncidenceAlgebra.OrderComplex
public import EnumerativeCombinatorics.Poset.Graded

/-!
# Möbius functions of induced subposets

Let `P` be a locally finite poset with a `0̂` and `Q = {x : p x}` an induced subposet containing
`0̂`. The Möbius function `y ↦ μ_Q(0̂, y)` is determined by a recursion in `P`: if `G : P → ℤ`
satisfies `G(x) + ∑_{r < x, r ∉ Q} G(r) μ_P(r, x) = μ_P(0̂, x)` for every `x`, then
`μ_Q(0̂, y) = G(y)` for every `y ∈ Q`. Solving the recursion by splitting off the last element
of a chain gives the chain formula of Lemma 3.16.4 for `μ_Q(0̂, y)`.

We also record the facts on chains and on `P̂` used for Proposition 3.16.5 and Corollary 3.16.6.

## Main results

* `mu_subtype_bot_eq_of_add_sum`: the characterisation above.
* `mu_finset_bot_eq_sum_chains`: `μ_Q(0̂, y) = ∑ (-1)^k μ_P(t₀,t₁) ⋯ μ_P(t_k,t_{k+1})` over the
  chains `0̂ = t₀ < ⋯ < t_{k+1} = y` of `P` with every `t_i ∉ Q` (`1 ≤ i ≤ k`).
* `chainCount_compl_eq_card`: those chains from `0̂` to `1̂` are the chains of length `k + 1` of
  `Q̄ = (P - Q) ∪ {0̂, 1̂}`.
* `prod_neg_one_pow_posetRank_sub`: telescoping of `(-1)^{ρ(c_{i+1}) - ρ(c_i)}` along a chain.
* `mu_hat_bot_top_eq_mu_finset`: for `R ⊆ P - {0̂, 1̂}`, `μ_{R̂}(0̂,1̂) = μ_{R ∪ {0̂,1̂}}(0̂,1̂)`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012], Section 3.16.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset IncidenceAlgebra

variable {α : Type*} [PartialOrder α] [DecidableEq α] [LocallyFiniteOrder α] [OrderBot α]

/-- Summing the recursion of `mu_subtype_bot_eq_of_add_sum` over `[0̂, y]`:
`∑_{x ∈ [0̂, y] ∩ Q} G(x) = δ(0̂, y)` for `y ∈ Q`. -/
private theorem sum_Icc_filter_eq_of_add_sum (p : α → Prop) [DecidablePred p] (G : α → ℤ)
    (hG : ∀ x, G x + ∑ r ∈ Ico ⊥ x with ¬ p r, G r * mu ℤ r x = mu ℤ ⊥ x)
    (y : α) (hy : p y) :
    ∑ x ∈ Icc ⊥ y with p x, G x = if (⊥ : α) = y then 1 else 0 := by
  rw [← sum_Icc_mu_right (𝕜 := ℤ) (⊥ : α) y, sum_congr rfl fun x _ => (hG x).symm, sum_add_distrib]
  have hswap : ∑ x ∈ Icc ⊥ y, ∑ r ∈ Ico ⊥ x with ¬ p r, G r * mu ℤ r x =
      ∑ r ∈ Ico ⊥ y with ¬ p r, ∑ x ∈ Ioc r y, G r * mu ℤ r x := by
    refine sum_comm' fun x r => ?_
    simp only [mem_Icc, mem_filter, mem_Ico, mem_Ioc, bot_le, true_and]
    exact ⟨fun ⟨hxy, hrx, hr⟩ => ⟨⟨hrx, hxy⟩, hrx.trans_le hxy, hr⟩,
      fun ⟨⟨hrx, hxy⟩, _, hr⟩ => ⟨hxy, hrx, hr⟩⟩
  have hinner : ∀ r ∈ (Ico ⊥ y).filter (fun r => ¬ p r), ∑ x ∈ Ioc r y, G r * mu ℤ r x = - G r := by
    intro r hr
    have hry : r < y := (mem_Ico.1 (mem_filter.1 hr).1).2
    have h := sum_Icc_mu_right (𝕜 := ℤ) r y
    rw [if_neg hry.ne, Icc_eq_cons_Ioc hry.le, sum_cons, mu_self] at h
    rw [← mul_sum, show ∑ x ∈ Ioc r y, mu ℤ r x = -1 by linarith, mul_neg_one]
  rw [hswap, sum_congr rfl hinner, sum_neg_distrib]
  have hfilt : (Icc ⊥ y).filter (fun x => ¬ p x) = (Ico ⊥ y).filter (fun x => ¬ p x) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_Ico]
    exact ⟨fun ⟨⟨h0, h1⟩, hx⟩ => ⟨⟨h0, lt_of_le_of_ne h1 fun h => hx (h ▸ hy)⟩, hx⟩,
      fun ⟨⟨h0, h1⟩, hx⟩ => ⟨⟨h0, h1.le⟩, hx⟩⟩
  have := sum_filter_add_sum_filter_not (Icc ⊥ y) p G
  rw [hfilt] at this
  linarith

/-- Let `Q = {x : p x}` be an induced subposet containing `0̂`. If `G : P → ℤ` satisfies
`G(x) + ∑_{r < x, r ∉ Q} G(r) μ_P(r, x) = μ_P(0̂, x)` for every `x ∈ P`, then
`μ_Q(0̂, y) = G(y)` for every `y ∈ Q`. -/
theorem mu_subtype_bot_eq_of_add_sum (p : α → Prop) [DecidablePred p] (hb : p ⊥) (G : α → ℤ)
    (hG : ∀ x, G x + ∑ r ∈ Ico ⊥ x with ¬ p r, G r * mu ℤ r x = mu ℤ ⊥ x)
    (y : α) (hy : p y) : mu ℤ (⟨⊥, hb⟩ : {x // p x}) ⟨y, hy⟩ = G y := by
  suffices h : ∀ y' : {x // p x}, mu ℤ (⟨⊥, hb⟩ : {x // p x}) y' = G y' from h ⟨y, hy⟩
  intro y'
  induction h : #(Ico (⟨⊥, hb⟩ : {x // p x}) y') using Nat.strong_induction_on generalizing y'
    with
  | _ n ih =>
    have key := sum_Icc_filter_eq_of_add_sum p G hG y' y'.2
    rw [mu_apply]
    split_ifs with hby
    · subst hby
      simpa using (hG ⊥).symm
    · have hne : (⊥ : α) ≠ y' := fun h => hby (Subtype.ext h)
      have hlt : (⊥ : α) < y' := lt_of_le_of_ne bot_le hne
      rw [if_neg hne, Icc_eq_cons_Ico hlt.le, filter_cons, if_pos y'.2, sum_cons] at key
      rw [sum_congr rfl fun x hx => ih _ (h ▸ card_Ico_lt_card_Ico_of_mem hx) x rfl,
        subtype_Ico_eq, sum_subtype_eq_sum_filter]
      linarith

section Chains

variable [Fintype α]

omit [LocallyFiniteOrder α] [OrderBot α] [DecidableEq α] in
/-- A finite poset has no chain with more elements than the poset. -/
theorem not_strictMono_of_card_lt {k : ℕ} (hk : Fintype.card α < k) (c : Fin k → α) :
    ¬ StrictMono c := fun hc => by
  have := Fintype.card_le_of_injective c hc.injective
  simp only [Fintype.card_fin] at this
  omega

open Classical in
/-- `∑ μ_P(t₀,t₁) ⋯ μ_P(t_k,t_{k+1})` over the chains `0̂ = t₀ < t₁ < ⋯ < t_{k+1} = x` of `P`
with every `t_i ∉ Q` (`1 ≤ i ≤ k`). -/
private noncomputable def chainMuSum (Q : Finset α) (k : ℕ) (x : α) : ℤ :=
  ∑ c ∈ {c : Fin (k + 2) → α | StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last (k + 1)) = x ∧
      ∀ i : Fin k, c i.succ.castSucc ∉ Q},
    ∏ i : Fin (k + 1), mu ℤ (c i.castSucc) (c i.succ)

open Classical in
private theorem chainMuSum_zero (Q : Finset α) (x : α) :
    chainMuSum Q 0 x = if ⊥ < x then mu ℤ ⊥ x else 0 := by
  unfold chainMuSum
  split_ifs with hx
  · rw [sum_eq_single_of_mem ![⊥, x]]
    · simp
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, rfl, rfl, fun i => i.elim0⟩
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      rw [Fin.fin_one_eq_zero i]
      simpa using hx
    · intro c hc hne
      simp only [mem_filter, mem_univ, true_and] at hc
      exact absurd (funext fun i => by
        fin_cases i
        · simpa using hc.2.1
        · simpa using hc.2.2.1) hne
  · rw [sum_eq_zero]
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    exact absurd (hc.2.2.1 ▸ hc.2.1 ▸ hc.1 (show (0 : Fin 2) < Fin.last 1 by decide)) hx

open Classical in
/-- Splitting off the last element `t_k` of the chain. -/
private theorem chainMuSum_succ (Q : Finset α) (k : ℕ) (x : α) :
    chainMuSum Q (k + 1) x =
      ∑ r ∈ Ico ⊥ x with r ∉ Q, chainMuSum Q k r * mu ℤ r x := by
  unfold chainMuSum
  simp_rw [sum_mul]
  rw [sum_sigma']
  refine sum_nbij' (fun c => ⟨c (Fin.last (k + 1)).castSucc, Fin.init c⟩)
    (fun p => Fin.snoc p.2 x) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    obtain ⟨hc, h0, hl, hQ⟩ := hc
    simp only [mem_sigma, mem_filter, mem_Ico, bot_le, true_and, mem_univ]
    refine ⟨⟨hl ▸ hc (Fin.castSucc_lt_last _),
      by simpa only [Fin.succ_last] using hQ (Fin.last k)⟩,
      hc.comp Fin.strictMono_castSucc, by simp [Fin.init, h0], rfl, fun i => ?_⟩
    have := hQ i.castSucc
    rw [Fin.succ_castSucc] at this
    exact this
  · rintro ⟨r, c⟩ hc
    simp only [mem_sigma, mem_filter, mem_Ico, bot_le, true_and, mem_univ] at hc
    obtain ⟨⟨hrx, hrQ⟩, hc, h0, hl, hQ⟩ := hc
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_, by simp, fun i => ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      induction i using Fin.lastCases with
      | last => simpa [hl] using hrx
      | cast j =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hc Fin.castSucc_lt_succ
    · rw [Fin.snoc_apply_zero, h0]
    · induction i using Fin.lastCases with
      | last => simpa [hl] using hrQ
      | cast j =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hQ j
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only
    rw [← hc.2.2.1, Fin.snoc_init_self]
  · rintro ⟨r, c⟩ hc
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hc
    simp only [Fin.snoc_castSucc, Fin.init_snoc]
    rw [hc.2.2.2.1]
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    rw [Fin.prod_univ_castSucc, Fin.succ_last, hc.2.2.1]
    congr 1

open Classical in
/-- **Lemma 3.16.4**, for an arbitrary upper end point: if `Q` is an induced subposet of `P`
containing `0̂` and `y ≠ 0̂` lies in `Q`, then `μ_Q(0̂,y) = ∑ (-1)^k μ_P(t₀,t₁) ⋯ μ_P(t_k,t_{k+1})`
over the chains `0̂ = t₀ < t₁ < ⋯ < t_{k+1} = y` of `P` with every `t_i ∉ Q` (`1 ≤ i ≤ k`). -/
theorem mu_finset_bot_eq_sum_chains (Q : Finset α) (hb : ⊥ ∈ Q) {y : α} (hy : y ∈ Q)
    (hy0 : y ≠ ⊥) :
    mu ℤ (⟨⊥, hb⟩ : Q) ⟨y, hy⟩ =
      ∑ k ∈ range (Fintype.card α),
        ∑ c ∈ {c : Fin (k + 2) → α | StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last (k + 1)) = y ∧
            ∀ i : Fin k, c i.succ.castSucc ∉ Q},
          (-1) ^ k * ∏ i : Fin (k + 1), mu ℤ (c i.castSucc) (c i.succ) := by
  let G : α → ℤ := fun x =>
    if x = ⊥ then 1 else ∑ k ∈ range (Fintype.card α), (-1) ^ k * chainMuSum Q k x
  have hG : ∀ x, G x + ∑ r ∈ Ico ⊥ x with r ∉ Q, G r * mu ℤ r x = mu ℤ ⊥ x := by
    intro x
    by_cases hx : x = ⊥
    · subst hx
      simp [G]
    have hG' : ∀ r ∈ (Ico ⊥ x).filter (· ∉ Q), G r * mu ℤ r x =
        ∑ k ∈ range (Fintype.card α), (-1) ^ k * (chainMuSum Q k r * mu ℤ r x) := by
      intro r hr
      have hr0 : r ≠ ⊥ := fun h => (mem_filter.1 hr).2 (h ▸ hb)
      simp only [G, if_neg hr0, sum_mul, mul_assoc]
    have hK : ∑ k ∈ range (Fintype.card α), (-1) ^ k * chainMuSum Q k x =
        ∑ k ∈ range (Fintype.card α + 1), (-1) ^ k * chainMuSum Q k x := by
      have h0 : chainMuSum Q (Fintype.card α) x = 0 := sum_eq_zero fun c hc =>
        ((not_strictMono_of_card_lt (by omega) c) (mem_filter.1 hc).2.1).elim
      rw [sum_range_succ, h0, mul_zero, add_zero]
    rw [sum_congr rfl hG', sum_comm]
    simp only [G, if_neg hx]
    rw [hK, sum_range_succ', chainMuSum_zero, if_pos (bot_lt_iff_ne_bot.2 hx)]
    simp only [chainMuSum_succ, pow_zero, one_mul]
    rw [add_assoc, add_comm (mu ℤ ⊥ x), ← add_assoc, ← sum_add_distrib]
    have h0 : ∀ k ∈ range (Fintype.card α), (-1) ^ (k + 1) *
        (∑ r ∈ Ico ⊥ x with r ∉ Q, chainMuSum Q k r * mu ℤ r x) +
          ∑ r ∈ Ico ⊥ x with r ∉ Q, (-1) ^ k * (chainMuSum Q k r * mu ℤ r x) = 0 := by
      intro k _
      rw [mul_sum, ← sum_add_distrib]
      exact sum_eq_zero fun r _ => by ring
    rw [sum_eq_zero h0, zero_add]
  refine (mu_subtype_bot_eq_of_add_sum (· ∈ Q) hb G hG y hy).trans ?_
  simp only [G, if_neg hy0, chainMuSum, mul_sum]

omit [LocallyFiniteOrder α] in
open Classical in
/-- The chains `0̂ = t₀ < ⋯ < t_{k+1} = 1̂` of `P` with every `t_i ∉ Q` (`1 ≤ i ≤ k`) are the
chains of length `k + 1` from `0̂` to `1̂` of the induced subposet `Q̄ = (P - Q) ∪ {0̂, 1̂}`. -/
theorem chainCount_compl_eq_card [OrderTop α] (Q : Finset α) (k : ℕ) :
    chainCount (⟨⊥, by simp⟩ : ↥((univ \ Q) ∪ {⊥, ⊤})) ⟨⊤, by simp⟩ (k + 1) =
      #{c : Fin (k + 2) → α | StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last (k + 1)) = ⊤ ∧
          ∀ i : Fin k, c i.succ.castSucc ∉ Q} := by
  unfold chainCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun f _ => Subtype.val ∘ f) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    obtain ⟨hf, h0, hl⟩ := hf
    refine ⟨(Subtype.strictMono_coe _).comp hf, by simp [h0], by simp [hl], fun i => ?_⟩
    have hmem := (f i.succ.castSucc).2
    simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hmem
    have hlt0 : (⊥ : α) < f i.succ.castSucc := by
      have := hf (show (0 : Fin (k + 2)) < i.succ.castSucc by simp [Fin.lt_def])
      rw [h0] at this
      exact this
    have hltl : (f i.succ.castSucc : α) < ⊤ := by
      have := hf (show i.succ.castSucc < Fin.last (k + 1) from Fin.castSucc_lt_last _)
      rw [hl] at this
      exact this
    rcases hmem with h | h | h
    · exact h
    · exact absurd h hlt0.ne'
    · exact absurd h hltl.ne
  · intro f _ g _ h
    funext i
    exact Subtype.ext (congrFun h i)
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    obtain ⟨hc, h0, hl, hQ⟩ := hc
    have hmem : ∀ i, c i ∈ (univ \ Q) ∪ {⊥, ⊤} := by
      intro i
      simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
      by_cases h0' : i = 0
      · exact Or.inr (Or.inl (by rw [h0', h0]))
      by_cases hl' : i = Fin.last (k + 1)
      · exact Or.inr (Or.inr (by rw [hl', hl]))
      left
      have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.2 fun h => h0' (Fin.ext h)
      have hi2 : i.val < k + 1 := by
        have : i.val ≠ k + 1 := fun h => hl' (Fin.ext h)
        omega
      have e : i = (⟨i.val - 1, by omega⟩ : Fin k).succ.castSucc := by
        ext
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rw [e]
      exact hQ _
    refine ⟨fun i => ⟨c i, hmem i⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun i j hij => hc hij, Subtype.ext h0, Subtype.ext hl⟩

end Chains

section Graded

variable {α : Type*} [PartialOrder α]

/-- In a graded poset, `∏ (-1)^{ρ(c_{i+1}) - ρ(c_i)} = (-1)^{ρ(c_m) - ρ(c_0)}` along a
monotone sequence `c_0 ≤ ⋯ ≤ c_m`. -/
theorem prod_neg_one_pow_posetRank_sub (hg : IsGraded α) {m : ℕ} (c : Fin (m + 1) → α)
    (hc : Monotone c) :
    ∏ i : Fin m, ((-1 : ℤ) ^ (posetRank (c i.succ) - posetRank (c i.castSucc))) =
      (-1) ^ (posetRank (c (Fin.last m)) - posetRank (c 0)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have h := ih (fun i => c i.castSucc) (hc.comp Fin.strictMono_castSucc.monotone)
    simp only [Fin.castSucc_zero] at h
    simp only [Fin.succ_castSucc]
    rw [h, Fin.succ_last, ← pow_add]
    have hρ := hg.posetRank_strictMono.monotone
    have h1 := hρ (hc (Fin.zero_le (Fin.last m).castSucc))
    have h2 : posetRank (c (Fin.last m).castSucc) ≤ posetRank (c (Fin.last (m + 1))) :=
      hρ (hc (Fin.castSucc_lt_last _).le)
    simp only [Nat.succ_eq_add_one] at *
    congr 1
    omega

end Graded

section Hat

variable {α : Type*} [PartialOrder α] [BoundedOrder α]

/-- The map `R̂ → P` sending the new `0̂` and `1̂` to those of `P` and `r ∈ R` to `r`. -/
private def hatVal (R : Finset α) (x : Hat R) : α :=
  match (x : WithBot (WithTop R)) with
  | none => ⊥
  | some none => ⊤
  | some (some r) => r

/-- If `R ⊆ P - {0̂, 1̂}` and `Q = R ∪ {0̂, 1̂}` with `0̂ ≠ 1̂`, then `R̂ ≅ Q`, so that
`μ_{R̂}(0̂, 1̂) = μ_Q(0̂, 1̂)`. -/
theorem mu_hat_bot_top_eq_mu_finset [DecidableEq α] [LocallyFiniteOrder α] (R Q : Finset α)
    (hbt : (⊥ : α) ≠ ⊤) (hbR : ⊥ ∉ R) (htR : ⊤ ∉ R) (hQ : ∀ x, x ∈ Q ↔ x ∈ R ∨ x = ⊥ ∨ x = ⊤)
    (hb : ⊥ ∈ Q) (ht : ⊤ ∈ Q) :
    mu ℤ (⊥ : Hat R) ⊤ = mu ℤ (⟨⊥, hb⟩ : Q) ⟨⊤, ht⟩ := by
  have hR : ∀ r : R, (r : α) ≠ ⊥ ∧ (r : α) ≠ ⊤ := fun r =>
    ⟨fun h => hbR (h ▸ r.2), fun h => htR (h ▸ r.2)⟩
  have hmem : ∀ x : Hat R, hatVal R x ∈ Q := by
    intro x
    rcases Hat.eq_bot_or_eq_top_or_exists_eq_embed x with rfl | rfl | ⟨r, rfl⟩
    · exact hb
    · exact ht
    · exact (hQ _).2 (Or.inl r.2)
  have hle : ∀ x y : Hat R, hatVal R x ≤ hatVal R y ↔ x ≤ y := by
    have hatVal_bot : hatVal R ⊥ = ⊥ := rfl
    have hatVal_top : hatVal R ⊤ = ⊤ := rfl
    have hatVal_embed : ∀ r : R, hatVal R (Hat.embed R r) = r := fun _ => rfl
    intro x y
    rcases Hat.eq_bot_or_eq_top_or_exists_eq_embed x with rfl | rfl | ⟨a, rfl⟩ <;>
      rcases Hat.eq_bot_or_eq_top_or_exists_eq_embed y with rfl | rfl | ⟨b, rfl⟩ <;>
      simp [hatVal_bot, hatVal_top, hatVal_embed, (hR _).1, (hR _).2, Ne.symm hbt,
        Ne.symm (Hat.bot_ne_top (α := R))]
  let f : Hat R ↪o Q :=
    OrderEmbedding.ofMapLEIff (fun x => ⟨hatVal R x, hmem x⟩) fun x y => hle x y
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rcases (hQ y).1 hy with h | rfl | rfl
    · exact ⟨Hat.embed R ⟨y, h⟩, rfl⟩
    · exact ⟨⊥, rfl⟩
    · exact ⟨⊤, rfl⟩
  exact (mu_orderIso_apply (𝕜 := ℤ) (OrderIso.ofSurjective f hsurj) ⊥ ⊤).symm

end Hat

end EnumerativeCombinatorics
