/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Differential.Basic
public import EnumerativeCombinatorics.Poset.Differential.SaturatedChains

/-!
# Differential posets: the operators U and D (Section 3.21)

Results of Section 3.21 of Stanley, *Enumerative Combinatorics* Vol. 1, on the up and down
operators `U`, `D` of a differential poset: finiteness of covers and levels, the characterization
`DU - UD = rI` of `r`-differential posets (Proposition 3.21.3), `DP̄ = (U + r)P̄`
(Proposition 3.21.4), the counts of Example 3.21.5, and the exponential identities of
Theorem 3.21.6 in an abstract `ℚ`-algebra with `DU - UD = r`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries

section Finite

variable {α : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α] {r : ℕ}

/-- In an `r`-differential poset every element is covered by only finitely many elements
(p. 382). -/
@[enumerative_combinatorics "lem_3_21_p382_up_covers_finite"]
theorem IsDifferential.finite_setOf_covBy (h : IsDifferential α r) (t : α) :
    {u | t ⋖ u}.Finite := by
  have h1 := h.card_up t
  rw [(finite_setOf_covBy_left t).encard_eq_coe_toFinset_card] at h1
  exact Set.finite_of_encard_eq_coe (by rw [h1]; norm_cast)

/-- In an `r`-differential poset each level `P_n` is finite (implicit on p. 382). -/
@[enumerative_combinatorics "lem_3_21_p382_level_finite"]
theorem IsDifferential.finite_rankLevel (h : IsDifferential α r) (n : ℕ) :
    (rankLevel α n).Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (⊥ : α)).subset fun t ht => ?_
    exact posetRank_eq_zero_iff_eq_bot.1 ht
  | succ n ih =>
    refine (ih.biUnion fun s _ => h.finite_setOf_covBy s).subset fun t ht => ?_
    obtain ⟨s, hs, hsn⟩ := h.isGraded.exists_covBy_of_posetRank_eq_succ ht
    exact Set.mem_biUnion (x := s) hsn hs

end Finite

open Finset in
/-- A double sum `∑_{a ∈ A} ∑_{b ∈ B a} f b`, regrouped over a finite set `S` containing every
`B a`: the coefficient of `f s` is the number of `a ∈ A` with `s ∈ B a`. -/
theorem sum_sum_eq_sum_mul_card {K α : Type*} [CommRing K] [DecidableEq α] (A : Finset α)
    (B : α → Finset α) (S : Finset α) (hS : ∀ a ∈ A, B a ⊆ S) (f : α → K) :
    ∑ a ∈ A, ∑ b ∈ B a, f b = ∑ s ∈ S, (#{a ∈ A | s ∈ B a} : K) * f s := by
  calc ∑ a ∈ A, ∑ b ∈ B a, f b = ∑ a ∈ A, ∑ s ∈ S, if s ∈ B a then f s else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hS a ha)]
    _ = ∑ s ∈ S, ∑ a ∈ A, if s ∈ B a then f s else 0 := Finset.sum_comm
    _ = ∑ s ∈ S, (#{a ∈ A | s ∈ B a} : K) * f s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- `D f` vanishes at an element covered by infinitely many elements. -/
theorem downOp_apply_of_not_finite {K α : Type*} [CommRing K] [PartialOrder α] (f : α → K)
    {t : α} (h : ¬{u : α | t ⋖ u}.Finite) : downOp K α f t = 0 := by
  simp [downOp, dif_neg h]

open Classical in
/-- The coefficient of `s` in `D t`. -/
theorem downOp_single_apply {K α : Type*} [CommRing K] [PartialOrder α] [DecidableEq α]
    (t s : α) :
    downOp K α (Pi.single t 1) s = if {u | s ⋖ u}.Finite ∧ s ⋖ t then 1 else 0 := by
  by_cases hs : {u | s ⋖ u}.Finite
  · rw [downOp_apply_of_finite _ hs]
    simp [Pi.single_apply, hs]
  · simp [downOp_apply_of_not_finite _ hs, hs]

open Classical in
/-- The coefficient of `u` in `U t`, when `u` covers finitely many elements. -/
theorem upOp_single_apply {K α : Type*} [CommRing K] [PartialOrder α] [DecidableEq α]
    (t u : α) (hu : {s | s ⋖ u}.Finite) :
    upOp K α (Pi.single t 1) u = if t ⋖ u then 1 else 0 := by
  rw [upOp_apply_of_finite _ hu]
  simp [Pi.single_apply]

open Finset in
/-- In an `r`-differential poset, the number of common upper covers of `t` and `x` minus the
number of their common lower covers is `r` if `x = t` and `0` otherwise. -/
theorem IsDifferential.card_covBy_sub_card_covBy {K : Type*} [CommRing K] {α : Type*}
    [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α] [DecidableEq α] {r : ℕ}
    (h : IsDifferential α r) (t x : α) :
    ((#{u ∈ (h.finite_setOf_covBy t).toFinset | x ∈ (finite_setOf_covBy_left u).toFinset} : ℕ) :
        K) - #{s ∈ (finite_setOf_covBy_left t).toFinset | x ∈ (h.finite_setOf_covBy s).toFinset} =
      if x = t then (r : K) else 0 := by
  have ea : (#{u ∈ (h.finite_setOf_covBy t).toFinset |
      x ∈ (finite_setOf_covBy_left u).toFinset} : ℕ∞) = {u | t ⋖ u ∧ x ⋖ u}.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext u
    simp
  have eb : (#{s ∈ (finite_setOf_covBy_left t).toFinset |
      x ∈ (h.finite_setOf_covBy s).toFinset} : ℕ∞) = {s | s ⋖ t ∧ s ⋖ x}.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext u
    simp
  split_ifs with hx
  · subst hx
    have h1 := h.card_up x
    simp only [and_self] at ea eb
    rw [← ea, ← eb] at h1
    have h2 : #{u ∈ (h.finite_setOf_covBy x).toFinset | x ∈ (finite_setOf_covBy_left u).toFinset} =
        #{s ∈ (finite_setOf_covBy_left x).toFinset | x ∈ (h.finite_setOf_covBy s).toFinset} + r :=
      by exact_mod_cast h1
    rw [h2]
    push_cast
    ring
  · have h1 := h.card_common x t hx
    have e1 : {u | u ⋖ x ∧ u ⋖ t} = {s | s ⋖ t ∧ s ⋖ x} := Set.ext fun _ => and_comm
    have e2 : {u | x ⋖ u ∧ t ⋖ u} = {u | t ⋖ u ∧ x ⋖ u} := Set.ext fun _ => and_comm
    rw [e1, e2, ← ea, ← eb] at h1
    rw [sub_eq_zero]
    exact congrArg Nat.cast (by exact_mod_cast h1.symm)

open Finset in
/-- In an `r`-differential poset, `DU - UD = rI` (Proposition 3.21.3, forward direction). -/
theorem IsDifferential.downOp_mul_upOp_sub {K : Type*} [CommRing K] {α : Type*}
    [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α] {r : ℕ} (h : IsDifferential α r) :
    downOp K α * upOp K α - upOp K α * downOp K α = (r : Module.End K (α → K)) := by
  classical
  refine LinearMap.ext fun f => funext fun t => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply,
    Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul]
  set Ut := (h.finite_setOf_covBy t).toFinset
  set Dt := (finite_setOf_covBy_left t).toFinset
  let S : Finset α := insert t (Ut.biUnion (fun u => (finite_setOf_covBy_left u).toFinset) ∪
    Dt.biUnion fun s => (h.finite_setOf_covBy s).toFinset)
  have hDU : downOp K α (upOp K α f) t =
      ∑ x ∈ S, (#{u ∈ Ut | x ∈ (finite_setOf_covBy_left u).toFinset} : K) * f x := by
    rw [downOp_apply_of_finite _ (h.finite_setOf_covBy t)]
    simp_rw [upOp_apply]
    exact sum_sum_eq_sum_mul_card _ _ _
      (fun u hu x hx => by
        simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr (Or.inl ⟨u, hu, hx⟩)) f
  have hUD : upOp K α (downOp K α f) t =
      ∑ x ∈ S, (#{s ∈ Dt | x ∈ (h.finite_setOf_covBy s).toFinset} : K) * f x := by
    rw [upOp_apply]
    simp_rw [downOp_apply_of_finite _ (h.finite_setOf_covBy _)]
    exact sum_sum_eq_sum_mul_card _ _ _
      (fun s hs x hx => by
        simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr (Or.inr ⟨s, hs, hx⟩)) f
  have key : ∀ x, ((#{u ∈ Ut | x ∈ (finite_setOf_covBy_left u).toFinset} : ℕ) : K) -
      #{s ∈ Dt | x ∈ (h.finite_setOf_covBy s).toFinset} = if x = t then (r : K) else 0 :=
    h.card_covBy_sub_card_covBy t
  rw [hDU, hUD, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, key, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' S t, if_pos (Finset.mem_insert_self _ _)]

open Finset in
/-- A locally finite graded poset with `0̂` satisfying `DU - UD = rI` with `r > 0` is
`r`-differential (Proposition 3.21.3, reverse direction). -/
theorem isDifferential_of_downOp_mul_upOp_sub {K : Type*} [Field K] [CharZero K]
    {α : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α] {r : ℕ} (hr : 0 < r)
    (hgr : IsGraded α)
    (hE : downOp K α * upOp K α - upOp K α * downOp K α = (r : Module.End K (α → K))) :
    IsDifferential α r := by
  classical
  have hE' : ∀ (f : α → K) (x : α),
      downOp K α (upOp K α f) x - upOp K α (downOp K α f) x = r * f x := fun f x => by
    simpa using congrArg (fun T : Module.End K (α → K) => T f x) hE
  have hfin : ∀ t : α, {u | t ⋖ u}.Finite := by
    intro t
    by_contra hinf
    have h1 := hE' (Pi.single t 1) t
    rw [downOp_apply_of_not_finite _ hinf, upOp_apply] at h1
    simp_rw [downOp_single_apply, Finset.sum_boole, Pi.single_eq_same, mul_one] at h1
    have hneg : ∀ n : ℕ, (0 : K) - n ≠ r := fun n hn => by
      have h2 : ((n + r : ℕ) : K) = 0 := by
        push_cast
        linear_combination -hn
      have := Nat.cast_eq_zero.1 h2
      omega
    exact hneg _ h1
  have hcount : ∀ t x : α, ∃ a b : ℕ, {u | x ⋖ u ∧ t ⋖ u}.encard = a ∧
      {s | s ⋖ x ∧ s ⋖ t}.encard = b ∧ (a : K) - b = r * (Pi.single t (1 : K) : α → K) x := by
    intro t x
    have h1 := hE' (Pi.single t 1) x
    rw [downOp_apply_of_finite _ (hfin x), upOp_apply] at h1
    simp_rw [downOp_single_apply, upOp_single_apply _ _ (finite_setOf_covBy_left _),
      Finset.sum_boole] at h1
    refine ⟨_, _, ?_, ?_, h1⟩ <;>
    · rw [← Set.encard_coe_eq_coe_finsetCard]
      congr 1
      ext
      simp [hfin]
  refine ⟨hr, hgr, fun t => ?_, fun s t hst => ?_⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := hcount t t
    simp only [and_self] at ha hb
    rw [Pi.single_eq_same, mul_one] at hab
    have : a = b + r := by
      have h2 : (a : K) = ((b + r : ℕ) : K) := by
        push_cast
        linear_combination hab
      exact_mod_cast h2
    rw [ha, hb, this]
    push_cast
    rfl
  · obtain ⟨a, b, ha, hb, hab⟩ := hcount t s
    rw [Pi.single_eq_of_ne hst, mul_zero, sub_eq_zero] at hab
    rw [ha, hb, Nat.cast_injective hab]

/-- Proposition 3.21.3: a locally finite graded poset with `0̂` is `r`-differential if and only
if `DU - UD = rI`. (Either side forces every element to have finitely many upper covers.) -/
@[enumerative_combinatorics "prop_3_21_3"]
theorem isDifferential_iff_downOp_mul_upOp_sub {K : Type*} [Field K] [CharZero K]
    {α : Type*} [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α] (r : ℕ) (hr : 0 < r)
    (hgr : IsGraded α) :
    IsDifferential α r ↔
      downOp K α * upOp K α - upOp K α * downOp K α = (r : Module.End K (α → K)) :=
  ⟨IsDifferential.downOp_mul_upOp_sub, isDifferential_of_downOp_mul_upOp_sub hr hgr⟩

section CommRing

variable {K : Type*} [CommRing K] {α : Type*} [PartialOrder α]

omit [PartialOrder α] in
/-- `⟨f, t⟩` is the coefficient of `t` in `f` (p. 382). -/
@[enumerative_combinatorics "lem_3_21_p382_pairing_single"]
theorem pairing_single (f : α → K) (t : α) : pairing f (Finsupp.single t 1) = f t := by
  simp [pairing]

variable [OrderBot α] [LocallyFiniteOrder α]

/-- Proposition 3.21.4: in an `r`-differential poset, `DP̄ = (U + r)P̄`, where `P̄ = 1`. -/
@[enumerative_combinatorics "prop_3_21_4"]
theorem IsDifferential.downOp_one {r : ℕ} (h : IsDifferential α r) :
    downOp K α 1 = upOp K α 1 + (r : K) • (1 : α → K) := by
  ext t
  have h1 := h.card_up t
  rw [(h.finite_setOf_covBy t).encard_eq_coe_toFinset_card,
    (finite_setOf_covBy_left t).encard_eq_coe_toFinset_card] at h1
  have h2 : (h.finite_setOf_covBy t).toFinset.card =
      (finite_setOf_covBy_left t).toFinset.card + r := by exact_mod_cast h1
  simp [downOp_apply_of_finite _ (h.finite_setOf_covBy t), upOp_apply, h2]

/-- Example 3.21.5(a): the coefficient of `t` in `U^{ρ(t)} 0̂` is `e(t)`, the number of saturated
chains from `0̂` to `t`. -/
@[enumerative_combinatorics "ex_3_21_5a"]
theorem upOp_pow_single_bot_apply [DecidableEq α] (t : α) :
    ((upOp K α) ^ posetRank t) (Pi.single ⊥ 1) t = (numSatChains α t : K) := by
  have : (Pi.single ⊥ 1 : α → K) = fun s => if s = ⊥ then 1 else 0 :=
    funext fun s => Pi.single_apply _ _ _
  rw [this, upOp_pow_ite_apply]
  rfl

/-- Example 3.21.5(b): in an `r`-differential poset, `∑_{t ∈ P_n} e(t) = ⟨Uⁿ 0̂, P̄ₙ⟩`. -/
@[enumerative_combinatorics "ex_3_21_5b"]
theorem IsDifferential.finsum_numSatChains [DecidableEq α] {r : ℕ} (_h : IsDifferential α r)
    (n : ℕ) :
    ∑ᶠ t ∈ rankLevel α n, (numSatChains α t : K) =
      ∑ᶠ t ∈ rankLevel α n, ((upOp K α) ^ n) (Pi.single ⊥ 1) t := by
  refine finsum_mem_congr rfl fun t ht => ?_
  change posetRank t = n at ht
  subst ht
  exact (upOp_pow_single_bot_apply t).symm

/-- Example 3.21.5(c): in an `r`-differential poset, `∑_{t ∈ P_n} e(t)² = ⟨DⁿUⁿ 0̂, 0̂⟩`. -/
@[enumerative_combinatorics "ex_3_21_5c"]
theorem IsDifferential.finsum_numSatChains_sq [DecidableEq α] {r : ℕ} (h : IsDifferential α r)
    (n : ℕ) :
    ∑ᶠ t ∈ rankLevel α n, ((numSatChains α t : K) ^ 2) =
      ((downOp K α) ^ n) (((upOp K α) ^ n) (Pi.single ⊥ 1)) ⊥ := by
  have hL := h.finite_rankLevel n
  have hsingle : ∀ t : α, (Pi.single t 1 : α → K) = fun s => if s = t then 1 else 0 :=
    fun t => funext fun s => Pi.single_apply _ _ _
  have hU : ((upOp K α) ^ n) (Pi.single ⊥ 1) =
      ∑ t ∈ hL.toFinset, (numSatChains α t : K) • Pi.single t 1 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Set.Finite.mem_toFinset]
    split_ifs with hx <;> rw [hL.mem_toFinset] at hx
    · change posetRank x = n at hx
      subst hx
      exact upOp_pow_single_bot_apply x
    · rw [hsingle, upOp_pow_ite_apply]
      have : IsEmpty {c : Fin (n + 1) → α // c 0 = ⊥ ∧ c (Fin.last n) = x ∧
          ∀ i : Fin n, c i.castSucc ⋖ c i.succ} :=
        ⟨fun c => hx (c.2.2.1 ▸ h.isGraded.posetRank_last_of_chain c.1 c.2.1 c.2.2.2)⟩
      simp
  rw [hU, map_sum, Finset.sum_apply, finsum_mem_eq_finite_toFinset_sum _ hL]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [hL.mem_toFinset] at ht
  change posetRank t = n at ht
  subst ht
  rw [map_smul, Pi.smul_apply, hsingle, downOp_pow_ite_apply h.finite_setOf_covBy, smul_eq_mul,
    sq]
  rfl

end CommRing

section Commutator

variable {A : Type*} [Ring A] [Algebra ℚ A] (U D : A) (r : ℚ)

/-- If `DU - UD = r`, then `DU^{n+1} = (n + 1) r Uⁿ + U^{n+1} D` (p. 383). -/
@[enumerative_combinatorics "lem_3_21_p383_d_u_pow"]
theorem mul_pow_succ_of_commutator (h : D * U - U * D = algebraMap ℚ A r) (n : ℕ) :
    D * U ^ (n + 1) = ((n + 1 : ℚ) * r) • U ^ n + U ^ (n + 1) * D := by
  have h' : D * U = r • (1 : A) + U * D := by
    rw [← Algebra.algebraMap_eq_smul_one, ← h]; abel
  induction n with
  | zero => simp [h']
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, smul_mul_assoc, mul_assoc, h', mul_add,
      mul_smul_comm, mul_one, ← mul_assoc, ← pow_succ, ← pow_succ, ← add_assoc, ← add_smul]
    push_cast
    ring_nf

/-- If `DU - UD = r`, then `D g(U) = r g'(U) + g(U) D` for every polynomial `g` (p. 383). -/
@[enumerative_combinatorics "lem_3_21_p383_d_poly"]
theorem mul_aeval_of_commutator (h : D * U - U * D = algebraMap ℚ A r) (g : Polynomial ℚ) :
    D * Polynomial.aeval U g =
      r • Polynomial.aeval U (Polynomial.derivative g) + Polynomial.aeval U g * D := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, smul_add, hp, hq]
    abel
  | monomial n a =>
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc]
    rcases n with _ | n
    · simp
    · rw [mul_pow_succ_of_commutator U D r h, Nat.add_sub_cancel]
      push_cast
      module

/-- If `DU - UD = r`, then `D^{n+1} U = (n + 1) r Dⁿ + U D^{n+1}`. -/
theorem pow_succ_mul_of_commutator (h : D * U - U * D = algebraMap ℚ A r) (n : ℕ) :
    D ^ (n + 1) * U = ((n + 1 : ℚ) * r) • D ^ n + U * D ^ (n + 1) := by
  have h' : D * U = r • (1 : A) + U * D := by
    rw [← Algebra.algebraMap_eq_smul_one, ← h]; abel
  induction n with
  | zero => simp [h']
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, mul_smul_comm, ← mul_assoc D U, h']
    simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc, ← pow_succ']
    push_cast
    module

/-- The coefficients of `e^{ax}`: `[xⁿ] e^{ax} = aⁿ / n!`. -/
theorem coeff_expSeries (a : A) (n : ℕ) :
    coeff n (expSeries a) = ((n.factorial : ℚ)⁻¹) • a ^ n := by
  simp [expSeries, coeff_mk]

/-- The constant coefficient of `e^{ax}` is `1`. -/
theorem constantCoeff_expSeries (a : A) : constantCoeff (expSeries a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expSeries]
  simp

/-- The Euler operator `x d/dx` on `A⟦x⟧`, `[xⁿ] θF = n [xⁿ] F`, which makes sense over a
noncommutative coefficient ring. -/
noncomputable def eulerDeriv (F : PowerSeries A) : PowerSeries A :=
  mk fun n => (n : ℚ) • coeff n F

/-- The coefficients of the Euler operator: `[xⁿ] θF = n [xⁿ] F`. -/
theorem coeff_eulerDeriv (F : PowerSeries A) (n : ℕ) :
    coeff n (eulerDeriv F) = (n : ℚ) • coeff n F := by
  simp [eulerDeriv, coeff_mk]

/-- The Leibniz rule for the Euler operator. -/
theorem eulerDeriv_mul (F G : PowerSeries A) :
    eulerDeriv (F * G) = eulerDeriv F * G + F * eulerDeriv G := by
  ext n
  simp only [coeff_eulerDeriv, map_add, coeff_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [smul_mul_assoc, mul_smul_comm, ← add_smul, ← hp]
  push_cast
  rfl

/-- The Euler operator on `e^{ax}`: `θ e^{ax} = x a e^{ax}`. -/
theorem eulerDeriv_expSeries (a : A) :
    eulerDeriv (expSeries a) = X * (C a * expSeries a) := by
  ext n
  rw [coeff_eulerDeriv, coeff_expSeries]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_C_mul, coeff_expSeries, mul_smul_comm, smul_smul, ← pow_succ']
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp

/-- A solution of `θF = x P F` is determined by its constant coefficient. -/
theorem eq_of_eulerDeriv_eq (P F G : PowerSeries A) (hF : eulerDeriv F = X * (P * F))
    (hG : eulerDeriv G = X * (P * G)) (h0 : constantCoeff F = constantCoeff G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simpa using h0
    · have key : ((m + 1 : ℕ) : ℚ) • coeff (m + 1) F = ((m + 1 : ℕ) : ℚ) • coeff (m + 1) G := by
        rw [← coeff_eulerDeriv, ← coeff_eulerDeriv, hF, hG, coeff_succ_X_mul, coeff_succ_X_mul,
          coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [ih p.2 (by omega)]
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have := congrArg (((m + 1 : ℕ) : ℚ)⁻¹ • ·) key
      simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using this

/-- A power series with coefficients in the image of `ℚ` is central in `A⟦x⟧`. -/
theorem commute_map_algebraMap (F : PowerSeries ℚ) (G : PowerSeries A) :
    Commute (map (algebraMap ℚ A) F) G := by
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Algebra.commutes]

/-- The constant `C (algebraMap ℚ A q)` is central in `A⟦x⟧` for every `q : ℚ`. -/
theorem commute_C_algebraMap (q : ℚ) (G : PowerSeries A) :
    Commute (C (algebraMap ℚ A q)) G := by
  rw [← PowerSeries.algebraMap_apply]
  exact Algebra.commutes q G

private theorem eulerDeriv_map_exp_subst (c : ℚ) :
    eulerDeriv (map (algebraMap ℚ A) ((exp ℚ).subst (c • X ^ 2 : PowerSeries ℚ))) =
      X * (C (algebraMap ℚ A (2 * c)) * X *
        map (algebraMap ℚ A) ((exp ℚ).subst (c • X ^ 2 : PowerSeries ℚ))) := by
  have hs : HasSubst (c • X ^ 2 : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero (by
    change constantCoeff (c • X ^ 2 : PowerSeries ℚ) = 0
    simp)
  have hd : d⁄dX ℚ (c • X ^ 2 : PowerSeries ℚ) = C (2 * c) * X := by
    rw [smul_eq_C_mul, Derivation.leibniz, Derivation.leibniz_pow, derivative_C, derivative_X]
    simp only [smul_eq_mul, map_mul, map_ofNat]
    ring_nf
  have hmap : ∀ F : PowerSeries ℚ,
      eulerDeriv (map (algebraMap ℚ A) F) = map (algebraMap ℚ A) (X * d⁄dX ℚ F) := fun F => by
    ext n
    rw [coeff_eulerDeriv, coeff_map, coeff_map]
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative, Algebra.smul_def, ← map_mul, mul_comm]
      push_cast
      rfl
  rw [hmap, derivative_subst hs, derivative_exp, hd]
  simp only [map_mul, map_C, map_X]
  rw [(commute_map_algebraMap _ _).eq]

/-- `D e^{Ux} = e^{Ux} D + r x e^{Ux}` when `DU - UD = r`. -/
theorem C_mul_expSeries_of_commutator (h : D * U - U * D = algebraMap ℚ A r) :
    C D * expSeries U = expSeries U * C D + C (algebraMap ℚ A r) * (X * expSeries U) := by
  ext n
  rcases n with _ | n
  · simp [constantCoeff_expSeries]
  · rw [map_add, coeff_C_mul, coeff_mul_C, coeff_C_mul, coeff_succ_X_mul, coeff_expSeries,
      coeff_expSeries, mul_smul_comm, mul_pow_succ_of_commutator U D r h, smul_mul_assoc,
      ← Algebra.smul_def, smul_add, smul_smul, smul_smul, add_comm]
    congr 2
    rw [Nat.factorial_succ]
    push_cast
    field_simp

/-- `e^{Dx} U = (U + r x) e^{Dx}` when `DU - UD = r`. -/
theorem expSeries_mul_C_of_commutator (h : D * U - U * D = algebraMap ℚ A r) :
    expSeries D * C U = (C U + C (algebraMap ℚ A r) * X) * expSeries D := by
  ext n
  rcases n with _ | n
  · simp [constantCoeff_expSeries]
  · rw [add_mul, map_add, coeff_C_mul, coeff_mul_C, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      coeff_expSeries, coeff_expSeries, smul_mul_assoc, pow_succ_mul_of_commutator U D r h,
      mul_smul_comm, ← Algebra.smul_def, smul_add, smul_smul, smul_smul, add_comm]
    congr 2
    rw [Nat.factorial_succ]
    push_cast
    field_simp

private theorem eulerDeriv_map_exp_subst_mul (h : D * U - U * D = algebraMap ℚ A r) (c : ℚ) :
    eulerDeriv (map (algebraMap ℚ A) ((exp ℚ).subst (c • X ^ 2 : PowerSeries ℚ)) *
        expSeries U * expSeries D) =
      X * ((C (U + D) + C (algebraMap ℚ A (2 * c - r)) * X) *
        (map (algebraMap ℚ A) ((exp ℚ).subst (c • X ^ 2 : PowerSeries ℚ)) *
          expSeries U * expSeries D)) := by
  have hUD : eulerDeriv (expSeries U * expSeries D) =
      X * ((C (U + D) - C (algebraMap ℚ A r) * X) * (expSeries U * expSeries D)) := by
    have hc : expSeries U * C D = C D * expSeries U - C (algebraMap ℚ A r) * (X * expSeries U) :=
      eq_sub_of_add_eq (C_mul_expSeries_of_commutator U D r h).symm
    rw [eulerDeriv_mul, eulerDeriv_expSeries, eulerDeriv_expSeries,
      (commute_X (expSeries U)).left_comm, ← mul_assoc (expSeries U), hc, map_add]
    simp only [mul_assoc, sub_mul, add_mul, mul_sub, mul_add]
    abel
  set E := map (algebraMap ℚ A) ((exp ℚ).subst (c • X ^ 2 : PowerSeries ℚ)) with hE
  have hEc : ∀ F : PowerSeries A, Commute E F := commute_map_algebraMap _
  rw [mul_assoc, eulerDeriv_mul, eulerDeriv_map_exp_subst, ← hE, hUD, (hEc X).left_comm,
    (hEc (C (U + D) - C (algebraMap ℚ A r) * X)).left_comm, map_sub, map_sub]
  simp only [sub_mul, add_mul, mul_sub, mul_add, mul_assoc]
  abel

private theorem constantCoeff_map_exp_subst_mul (c : ℚ) :
    constantCoeff (map (algebraMap ℚ A) ((exp ℚ).subst (c • X ^ 2 : PowerSeries ℚ)) *
        expSeries U * expSeries D) = 1 := by
  have h0 : MvPowerSeries.constantCoeff (c • X ^ 2 : PowerSeries ℚ) = 0 := by
    change constantCoeff (c • X ^ 2 : PowerSeries ℚ) = 0
    simp
  have hE : constantCoeff (map (algebraMap ℚ A) ((exp ℚ).subst (c • X ^ 2 : PowerSeries ℚ))) =
      1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    change algebraMap ℚ A (MvPowerSeries.constantCoeff _) = 1
    rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero h0),
      finsum_eq_single _ 0 (fun d hd ↦ by rw [map_pow, h0, zero_pow hd, smul_zero])]
    simp
  simp [hE, constantCoeff_expSeries]

/-- `e^{ax} e^{bx} = e^{(a+b)x}` when `a` and `b` commute. -/
theorem expSeries_mul_expSeries_of_commute {a b : A} (hab : Commute a b) :
    expSeries a * expSeries b = expSeries (a + b) := by
  have hc : expSeries a * C b = C b * expSeries a := by
    ext n
    rw [coeff_mul_C, coeff_C_mul, coeff_expSeries, smul_mul_assoc, mul_smul_comm,
      (hab.pow_left n).eq]
  refine eq_of_eulerDeriv_eq (C (a + b)) _ _ ?_ (eulerDeriv_expSeries _) ?_
  · rw [eulerDeriv_mul, eulerDeriv_expSeries, eulerDeriv_expSeries,
      (commute_X (expSeries a)).left_comm, ← mul_assoc (expSeries a), hc, map_add]
    simp only [mul_assoc, add_mul, mul_add]
  · rw [map_mul, constantCoeff_expSeries, constantCoeff_expSeries, constantCoeff_expSeries,
      one_mul]

/-- Theorem 3.21.6(a), equation (3.105): if `DU - UD = r`, then
`e^{(U+D)x} = e^{rx²/2} e^{Ux} e^{Dx}`. -/
@[enumerative_combinatorics "thm_3_21_6a"]
theorem expSeries_add_of_commutator (h : D * U - U * D = algebraMap ℚ A r) :
    expSeries (U + D) =
      PowerSeries.map (algebraMap ℚ A)
          ((PowerSeries.exp ℚ).subst ((r / 2) • PowerSeries.X ^ 2 : PowerSeries ℚ)) *
        expSeries U * expSeries D := by
  refine eq_of_eulerDeriv_eq (C (U + D)) _ _ (eulerDeriv_expSeries _) ?_ ?_
  · rw [eulerDeriv_map_exp_subst_mul U D r h, show 2 * (r / 2) - r = 0 by ring]
    simp
  · rw [constantCoeff_expSeries, constantCoeff_map_exp_subst_mul]

/-- Theorem 3.21.6(b), for a polynomial: if `DU - UD = r`, then `e^{Dx} g(U) = g(U + rx) e^{Dx}`.
The book's statement for `f(U) = ∑ₙ gₙ(U) yⁿ` follows coefficientwise in `y`. -/
@[enumerative_combinatorics "thm_3_21_6b"]
theorem expSeries_mul_C_aeval_of_commutator (h : D * U - U * D = algebraMap ℚ A r)
    (g : Polynomial ℚ) :
    expSeries D * PowerSeries.C (Polynomial.aeval U g) =
      Polynomial.aeval (PowerSeries.C U + (algebraMap ℚ A r) • PowerSeries.X) g *
        expSeries D := by
  rw [smul_eq_C_mul]
  induction g using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.aeval_C, PowerSeries.algebraMap_apply]
    exact (commute_C_algebraMap a _).eq.symm
  | add p q hp hq => rw [map_add, map_add, map_add, mul_add, add_mul, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval U) (Polynomial.C a * Polynomial.X ^ n),
      map_mul (Polynomial.aeval (C U + C (algebraMap ℚ A r) * X))
        (Polynomial.C a * Polynomial.X ^ n),
      Polynomial.aeval_X, Polynomial.aeval_X, map_mul C, ← mul_assoc, ih, mul_assoc,
      expSeries_mul_C_of_commutator U D r h]
    simp only [mul_assoc]

/-- Theorem 3.21.6(c), equation (3.106): if `DU - UD = r`, then
`e^{Dx} e^{Ux} = e^{rx²} e^{Ux} e^{Dx}`. -/
@[enumerative_combinatorics "thm_3_21_6c"]
theorem expSeries_mul_expSeries_of_commutator (h : D * U - U * D = algebraMap ℚ A r) :
    expSeries D * expSeries U =
      PowerSeries.map (algebraMap ℚ A)
          ((PowerSeries.exp ℚ).subst (r • PowerSeries.X ^ 2 : PowerSeries ℚ)) *
        expSeries U * expSeries D := by
  refine eq_of_eulerDeriv_eq (C (U + D) + C (algebraMap ℚ A r) * X) _ _ ?_ ?_ ?_
  · have hc := expSeries_mul_C_of_commutator U D r h
    rw [eulerDeriv_mul, eulerDeriv_expSeries, eulerDeriv_expSeries,
      (commute_X (expSeries D)).left_comm, ← mul_assoc (expSeries D), hc, map_add]
    simp only [mul_assoc, add_mul, mul_add]
    abel
  · rw [eulerDeriv_map_exp_subst_mul U D r h, show 2 * r - r = r by ring]
  · rw [map_mul, constantCoeff_expSeries, constantCoeff_expSeries,
      constantCoeff_map_exp_subst_mul, one_mul]

end Commutator

end EnumerativeCombinatorics
