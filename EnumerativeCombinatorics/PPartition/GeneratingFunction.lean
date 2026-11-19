/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.CompatibleFunction
public import EnumerativeCombinatorics.Poset.Basic

/-!
# (P,ω)-partitions: the generating functions

Sections 3.15.1 and 3.15.2 of Stanley, *Enumerative Combinatorics* Vol. 1: the fundamental lemma
(Lemma 3.15.3) splitting the `(P,ω)`-partitions over the Jordan–Hölder set, the generating function
of `S_w` (Lemma 3.15.4) and of all `(P,ω)`-partitions (Theorem 3.15.5), and the specializations
`G_{P,ω}` (Theorem 3.15.7), `Ω_{P,ω}` and `H_{P,ω}` (Theorem 3.15.8).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {α : Type*} [PartialOrder α] {p : ℕ}

/-- For a natural labeling `ω`, the `(P,ω)`-partitions are exactly the `P`-partitions. -/
@[enumerative_combinatorics "lem_3_15_p341_natural_iff"]
theorem isPOmegaPartition_iff_antitone_of_strictMono {ω : α ≃ Fin p} (hω : StrictMono ω)
    (σ : α → ℕ) : IsPOmegaPartition ω σ ↔ Antitone σ :=
  ⟨And.left, fun h => ⟨h, fun _ _ hst hω' => absurd (hω hst) (lt_asymm hω')⟩⟩

/-- For a dual natural labeling `ω`, the `(P,ω)`-partitions are exactly the strict
`P`-partitions. -/
@[enumerative_combinatorics "lem_3_15_p341_dual_natural_iff"]
theorem isPOmegaPartition_iff_strictAnti_of_strictAnti {ω : α ≃ Fin p} (hω : StrictAnti ω)
    (σ : α → ℕ) : IsPOmegaPartition ω σ ↔ StrictAnti σ :=
  ⟨fun h _ _ hst => h.2 _ _ hst (hω hst),
    fun h => ⟨h.antitone, fun _ _ hst _ => h hst⟩⟩

variable [Fintype α] [DecidableEq α] [DecidableLE α]

omit [DecidableEq α] in
/-- Lemma 3.15.3 (the fundamental lemma): `σ` is a `(P,ω)`-partition if and only if
`σ ∈ S_w` for a (necessarily unique) `w ∈ L(P,ω)`. -/
@[enumerative_combinatorics "lem_3_15_3"]
theorem isPOmegaPartition_iff_existsUnique_mem_compatSet (ω : α ≃ Fin p) (σ : α → ℕ) :
    IsPOmegaPartition ω σ ↔ ∃! w, w ∈ jordanHolderSet ω ∧ σ ∈ compatSet ω w := by
  obtain ⟨w₀, hw₀, huniq⟩ := existsUnique_isCompatible (σ ∘ ω.symm)
  have hkey : ∀ x y : Fin p, w₀.symm x ≤ w₀.symm y ↔
      compatKey (σ ∘ ω.symm) x ≤ compatKey (σ ∘ ω.symm) y := fun x y => by
    simpa using (((isCompatible_iff_strictMono _ _).1 hw₀).le_iff_le
      (a := w₀.symm x) (b := w₀.symm y)).symm
  have hJH : w₀ ∈ jordanHolderSet ω ↔ IsPOmegaPartition ω σ := by
    rw [jordanHolderSet, Finset.mem_filter_univ]
    simp only [Monotone, Function.comp_apply,
      hkey, compatKey, Prod.Lex.toLex_le_toLex, OrderDual.toDual_lt_toDual, OrderDual.toDual_inj,
      Equiv.symm_apply_apply, IsPOmegaPartition, Antitone]
    constructor
    · intro h
      refine ⟨fun s t hst => ?_, fun s t hst hω => ?_⟩
      · rcases h hst with h | ⟨h, -⟩
        · exact h.le
        · exact h.symm.le
      · rcases h hst.le with h | ⟨h, h'⟩
        · exact h
        · exact absurd h' (not_le.2 hω)
    · rintro ⟨hanti, hstrict⟩ s t hst
      rcases (hanti hst).lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h.symm, ?_⟩
        rcases hst.lt_or_eq with hlt | rfl
        · exact not_lt.1 fun hω => (hstrict s t hlt hω).ne h
        · exact le_rfl
  rw [← hJH]
  constructor
  · exact fun h => ⟨w₀, ⟨h, hw₀⟩, fun w hw => huniq w hw.2⟩
  · rintro ⟨w, ⟨hw, hc⟩, -⟩
    exact huniq w hc ▸ hw

/-! ### Lemma 3.15.4: the generating function of `S_w`

The exponent vectors of `S_w` form a cone `e + ℕ m_1 + ⋯ + ℕ m_p` with unique representations,
where `m_i` is the exponent of `x_{w'_1} ⋯ x_{w'_i}` and `e = ∑_{j ∈ D(w)} m_j`; multiplying the
indicator series of such a cone by `1 - x^{m_j}` removes the generator `m_j`. -/

/-- The power series `∑_{d ∈ C} x^d` of a set `C` of exponents. -/
private noncomputable def indicatorSeriesOfExps {σ : Type*} (C : Set (σ →₀ ℕ)) :
    MvPowerSeries σ ℤ :=
  fun d => by classical exact if d ∈ C then 1 else 0

/-- The cone `e + ∑_{i ∈ s} ℕ m_i` of exponents. -/
private def expCone {σ ι : Type*} (e : σ →₀ ℕ) (m : ι → σ →₀ ℕ) (s : Finset ι) :
    Set (σ →₀ ℕ) :=
  {d | ∃ a : ι → ℕ, d = e + ∑ i ∈ s, a i • m i}

private theorem expCone_sum_insert_update_smul {σ ι : Type*} [DecidableEq ι]
    (m : ι → σ →₀ ℕ) {s : Finset ι} {j : ι} (hj : j ∉ s) (a : ι → ℕ) (c : ℕ) :
    ∑ i ∈ insert j s, Function.update a j c i • m i = c • m j + ∑ i ∈ s, a i • m i := by
  rw [sum_insert hj, Function.update_self,
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]]

/-- If the coefficient of `m_j` is determined by a point of the cone, then the points of the
smaller cone are those of the larger one that are not `m_j` plus a point of the larger one. -/
private theorem mem_expCone_iff_insert {σ ι : Type*} [DecidableEq ι] (e : σ →₀ ℕ)
    (m : ι → σ →₀ ℕ) {s : Finset ι} {j : ι} (hj : j ∉ s)
    (hinj : ∀ a b : ι → ℕ, ∑ i ∈ insert j s, a i • m i = ∑ i ∈ insert j s, b i • m i →
      a j = b j) (d : σ →₀ ℕ) :
    d ∈ expCone e m s ↔ d ∈ expCone e m (insert j s) ∧
      ¬ (m j ≤ d ∧ d - m j ∈ expCone e m (insert j s)) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨⟨Function.update a j 0, by
      rw [expCone_sum_insert_update_smul m hj, zero_smul, zero_add]⟩, ?_⟩
    rintro ⟨hle, b, hb⟩
    have hd : ∑ i ∈ insert j s, Function.update a j 0 i • m i =
        ∑ i ∈ insert j s, Function.update b j (b j + 1) i • m i := by
      rw [expCone_sum_insert_update_smul m hj, expCone_sum_insert_update_smul m hj, zero_smul,
        zero_add]
      refine add_left_cancel (a := e) ?_
      rw [← tsub_add_cancel_of_le hle, hb, sum_insert hj, add_smul, one_smul]
      abel
    simpa using hinj _ _ hd
  · rintro ⟨⟨a, rfl⟩, hn⟩
    by_cases ha : a j = 0
    · exact ⟨a, by rw [sum_insert hj, ha, zero_smul, zero_add]⟩
    · have h : e + ∑ i ∈ insert j s, a i • m i =
          e + ∑ i ∈ insert j s, Function.update a j (a j - 1) i • m i + m j := by
        rw [expCone_sum_insert_update_smul m hj, sum_insert hj]
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 ha), add_smul, one_smul]
        abel
      refine absurd ⟨?_, Function.update a j (a j - 1), ?_⟩ hn
      · exact h ▸ le_add_self
      · rw [h, add_tsub_cancel_right]

private theorem indicatorSeriesOfExps_expCone_insert_mul {σ ι : Type*} [DecidableEq ι]
    (e : σ →₀ ℕ) (m : ι → σ →₀ ℕ) {s : Finset ι} {j : ι} (hj : j ∉ s)
    (hinj : ∀ a b : ι → ℕ, ∑ i ∈ insert j s, a i • m i = ∑ i ∈ insert j s, b i • m i →
      a j = b j) :
    indicatorSeriesOfExps (expCone e m (insert j s)) * (1 - MvPowerSeries.monomial (m j) 1) =
      indicatorSeriesOfExps (expCone e m s) := by
  classical
  ext d
  rw [mul_sub, mul_one, map_sub, MvPowerSeries.coeff_mul_monomial]
  simp only [MvPowerSeries.coeff_apply, indicatorSeriesOfExps, mul_one]
  have key := mem_expCone_iff_insert e m hj hinj d
  have hsub : m j ≤ d → d - m j ∈ expCone e m (insert j s) → d ∈ expCone e m (insert j s) := by
    rintro hle ⟨b, hb⟩
    refine ⟨Function.update b j (b j + 1), ?_⟩
    rw [← tsub_add_cancel_of_le hle, hb, expCone_sum_insert_update_smul m hj, sum_insert hj,
      add_smul, one_smul]
    abel
  split_ifs <;> simp_all

/-- A cone `e + ∑_{i ∈ s} ℕ m_i` with unique representations has generating function
`x^e / ∏_{i ∈ s} (1 - x^{m_i})`. -/
private theorem indicatorSeriesOfExps_expCone_mul_prod {σ ι : Type*}
    (e : σ →₀ ℕ) (m : ι → σ →₀ ℕ) (s : Finset ι)
    (hinj : ∀ a b : ι → ℕ, ∑ i ∈ s, a i • m i = ∑ i ∈ s, b i • m i → ∀ i ∈ s, a i = b i) :
    indicatorSeriesOfExps (expCone e m s) * ∏ i ∈ s, (1 - MvPowerSeries.monomial (m i) 1) =
      MvPowerSeries.monomial e 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext d
    rw [MvPowerSeries.coeff_monomial]
    simp [indicatorSeriesOfExps, expCone, MvPowerSeries.coeff_apply]
  | insert j s hj ih =>
    rw [prod_insert hj, ← mul_assoc, indicatorSeriesOfExps_expCone_insert_mul e m hj
      (fun a b h => hinj a b h j (mem_insert_self j s))]
    refine ih fun a b h i hi => ?_
    have := hinj (Function.update a j 0) (Function.update b j 0) (by
      rw [expCone_sum_insert_update_smul m hj, expCone_sum_insert_update_smul m hj, h]) i
      (mem_insert_of_mem hi)
    rwa [Function.update_of_ne (ne_of_mem_of_not_mem hi hj),
      Function.update_of_ne (ne_of_mem_of_not_mem hi hj)] at this

/-- `y : [p] → ℕ` is weakly decreasing if and only if `y_k = a_{k+1} + ⋯ + a_p` for some `a`. -/
private theorem antitone_iff_exists_eq_sum_Icc (y : Fin p → ℕ) :
    Antitone y ↔ ∃ a : ℕ → ℕ, ∀ k : Fin p, y k = ∑ j ∈ Icc (k.val + 1) p, a j := by
  constructor
  · intro hy
    let Y : ℕ → ℕ := fun i => if h : i < p then y ⟨i, h⟩ else 0
    have hY : ∀ i, Y (i + 1) ≤ Y i := fun i => by
      simp only [Y]
      split_ifs with h1 h2
      · exact hy (Fin.mk_le_mk.2 (by omega))
      · omega
      · omega
      · exact le_rfl
    refine ⟨fun j => Y (j - 1) - Y j, fun k => ?_⟩
    have key : ∀ n k, k + n = p → Y k = ∑ j ∈ Icc (k + 1) p, (Y (j - 1) - Y j) := by
      intro n
      induction n with
      | zero =>
        intro k hk
        rw [Icc_eq_empty_of_lt (by omega), sum_empty]
        simp [Y, show ¬ k < p by omega]
      | succ n ih =>
        intro k hk
        rw [← insert_Icc_add_one_left_eq_Icc (by omega : k + 1 ≤ p), sum_insert (by simp),
          ← ih (k + 1) (by omega), Nat.add_sub_cancel]
        have := hY k
        omega
    simpa [Y, k.isLt] using key (p - k.val) k.val (by omega)
  · rintro ⟨a, ha⟩ i j hij
    rw [ha, ha]
    exact sum_le_sum_of_subset (Icc_subset_Icc (by simpa using hij) le_rfl)

/-- The tail sums `a_{k+1} + ⋯ + a_p`, `0 ≤ k < p`, determine `a_1, …, a_p`. -/
private theorem eq_of_forall_sum_Icc_eq {a b : ℕ → ℕ}
    (h : ∀ k : Fin p, ∑ j ∈ Icc (k.val + 1) p, a j = ∑ j ∈ Icc (k.val + 1) p, b j) :
    ∀ j ∈ Icc 1 p, a j = b j := by
  intro j hj
  rw [mem_Icc] at hj
  have h1 := h ⟨j - 1, by omega⟩
  simp only [show j - 1 + 1 = j by omega] at h1
  rw [← insert_Icc_add_one_left_eq_Icc hj.2, sum_insert (by simp), sum_insert (by simp)] at h1
  rcases hj.2.lt_or_eq with hlt | rfl
  · have h2 := h ⟨j, hlt⟩
    simp only at h2
    omega
  · simpa [Icc_eq_empty_of_lt] using h1

/-- The exponent vector of `x_{w'_1} ⋯ x_{w'_j}`. -/
private noncomputable def prefixExp (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) (j : ℕ) :
    α →₀ ℕ :=
  ∑ k ∈ univ.filter (fun k : Fin p => k.val < j), Finsupp.single (ω.symm (w k)) 1

omit [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α] in
private theorem prefixMonomial_eq_monomial_prefixExp (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p))
    (j : ℕ) : prefixMonomial ω w j = MvPolynomial.monomial (prefixExp ω w j) 1 := by
  rw [prefixExp, MvPolynomial.monomial_sum_one]
  rfl

omit [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α] in
private theorem prefixExp_apply_symm_apply (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) (j : ℕ)
    (k : Fin p) : prefixExp ω w j (ω.symm (w k)) = if k.val < j then 1 else 0 := by
  classical
  rw [prefixExp, Finsupp.finsetSum_apply]
  have : ∀ k' : Fin p, Finsupp.single (ω.symm (w k')) 1 (ω.symm (w k)) =
      if k' = k then 1 else 0 := fun k' => by
    rw [Finsupp.single_apply]
    exact if_congr (by simp) rfl rfl
  simp_rw [this]
  rw [sum_ite_eq']
  simp

omit [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α] in
private theorem sum_smul_prefixExp_apply_symm_apply (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p))
    (a : ℕ → ℕ) (k : Fin p) :
    (∑ j ∈ Icc 1 p, a j • prefixExp ω w j) (ω.symm (w k)) = ∑ j ∈ Icc (k.val + 1) p, a j := by
  classical
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, prefixExp_apply_symm_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_Icc]
  omega

omit [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α] in
/-- The exponent vectors of `S_w` form the cone `∑_{j ∈ D(w)} m_j + ℕ m_1 + ⋯ + ℕ m_p`. -/
private theorem mem_expCone_prefixExp_iff (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p))
    (d : α →₀ ℕ) :
    d ∈ expCone (∑ j ∈ descentSet ⇑w, prefixExp ω w j) (prefixExp ω w) (Icc 1 p) ↔
      IsCompatible w (⇑d ∘ ω.symm) := by
  have hdes : ∀ k : Fin p,
      (∑ j ∈ descentSet ⇑w, prefixExp ω w j) (ω.symm (w k)) = descentsFrom w k := fun k => by
    classical
    rw [Finsupp.finsetSum_apply]
    simp only [prefixExp_apply_symm_apply]
    rw [descentsFrom, card_filter]
    refine sum_congr rfl fun j _ => ?_
    congr 1
  have hd : ∀ x : α →₀ ℕ, d = x ↔ ∀ k : Fin p, d (ω.symm (w k)) = x (ω.symm (w k)) :=
    fun x => ⟨by rintro rfl; simp, fun h => Finsupp.ext fun t => by simpa using h (w.symm (ω t))⟩
  have hshift : ∀ y : Fin p → ℕ, ofShifted w y = ⇑d ∘ ω.symm ↔
      ∀ k, d (ω.symm (w k)) = y k + descentsFrom w k := fun y => by
    refine ⟨fun h k => by simpa using (congrFun h (w k)).symm, fun h => funext fun x => ?_⟩
    have := h (w⁻¹ x)
    simp only [perm_apply_inv_apply] at this
    simp [ofShifted, this]
  simp only [expCone, Set.mem_ofPred_eq, hd, Finsupp.add_apply,
    hdes, sum_smul_prefixExp_apply_symm_apply,
    isCompatible_iff_exists_antitone, hshift]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fun k => ∑ j ∈ Icc (k.val + 1) p, a j,
      (antitone_iff_exists_eq_sum_Icc _).2 ⟨a, fun _ => rfl⟩, fun k => by rw [ha, add_comm]⟩
  · rintro ⟨y, hy, hdy⟩
    obtain ⟨a, ha⟩ := (antitone_iff_exists_eq_sum_Icc y).1 hy
    exact ⟨a, fun k => by rw [hdy, ha, add_comm]⟩

omit [Fintype α] [DecidableEq α] [DecidableLE α] in
-- The statement keeps the section's `[PartialOrder α]`, which its proof does not use.
set_option linter.unusedSectionVars false in
/-- Lemma 3.15.4, (3.59):
`F_w = ∏_{j ∈ D(w)} x_{w'_1} ⋯ x_{w'_j} / ∏_{i=1}^p (1 - x_{w'_1} ⋯ x_{w'_i})`, with the
denominator cleared. -/
@[enumerative_combinatorics "lem_3_15_4"]
theorem compatGF_mul_compatDen (ω : α ≃ Fin p) (w : Equiv.Perm (Fin p)) :
    compatGF ω w * (compatDen ω w : MvPowerSeries α ℤ) = compatNum ω w := by
  classical
  have hGF : compatGF ω w = indicatorSeriesOfExps
      (expCone (∑ j ∈ descentSet ⇑w, prefixExp ω w j) (prefixExp ω w) (Icc 1 p)) := by
    ext d
    simp only [MvPowerSeries.coeff_apply, compatGF, indicatorSeriesOfExps]
    exact if_congr (mem_expCone_prefixExp_iff ω w d).symm rfl rfl
  have hinj : ∀ a b : ℕ → ℕ, ∑ i ∈ Icc 1 p, a i • prefixExp ω w i =
      ∑ i ∈ Icc 1 p, b i • prefixExp ω w i → ∀ i ∈ Icc 1 p, a i = b i := fun a b h =>
    eq_of_forall_sum_Icc_eq fun k => by
      rw [← sum_smul_prefixExp_apply_symm_apply ω w a k, h,
        sum_smul_prefixExp_apply_symm_apply]
  have hDen : (compatDen ω w : MvPowerSeries α ℤ) =
      ∏ i ∈ Icc 1 p, (1 - MvPowerSeries.monomial (prefixExp ω w i) 1) := by
    simp only [compatDen, prefixMonomial_eq_monomial_prefixExp]
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_monomial]
  have hNum : (compatNum ω w : MvPowerSeries α ℤ) =
      MvPowerSeries.monomial (∑ j ∈ descentSet ⇑w, prefixExp ω w j) 1 := by
    simp only [compatNum, prefixMonomial_eq_monomial_prefixExp,
      ← MvPolynomial.monomial_sum_one, MvPolynomial.coe_monomial]
  rw [hGF, hDen, hNum, indicatorSeriesOfExps_expCone_mul_prod _ _ _ hinj]

omit [DecidableEq α] in
/-- Theorem 3.15.5, (3.61): `F_{P,ω} = ∑_{w ∈ L(P,ω)} ∏_{j ∈ D(w)} x_{w'_1} ⋯ x_{w'_j} /
∏_{i=1}^p (1 - x_{w'_1} ⋯ x_{w'_i})` (each denominator is a unit of `MvPowerSeries α ℤ`). -/
@[enumerative_combinatorics "thm_3_15_5"]
theorem pOmegaGF_eq_sum (ω : α ≃ Fin p) :
    pOmegaGF ω = ∑ w ∈ jordanHolderSet ω,
      (compatNum ω w : MvPowerSeries α ℤ) * Ring.inverse (compatDen ω w : MvPowerSeries α ℤ) := by
  classical
  -- the denominator `∏_{i=1}^p (1 - x_{w'_1} ⋯ x_{w'_i})` has constant term `1`
  have hU : ∀ w, IsUnit (compatDen ω w : MvPowerSeries α ℤ) := fun w => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, compatDen, map_prod, prod_eq_one]
    · exact isUnit_one
    intro i hi
    rw [mem_Icc] at hi
    rw [map_sub, map_one, prefixMonomial, map_prod, prod_eq_zero (i := ⟨0, by omega⟩)
      (by simp only [mem_filter, mem_univ, true_and]; omega) (by simp), sub_zero]
  have hF : ∀ w, (compatNum ω w : MvPowerSeries α ℤ) *
      Ring.inverse (compatDen ω w : MvPowerSeries α ℤ) = compatGF ω w := fun w => by
    rw [← compatGF_mul_compatDen, mul_assoc, Ring.mul_inverse_cancel _ (hU w), mul_one]
  rw [sum_congr rfl fun w _ => hF w]
  ext d
  rw [map_sum]
  simp only [MvPowerSeries.coeff_apply, pOmegaGF, compatGF]
  by_cases h : ∃ w₀ ∈ jordanHolderSet ω, IsCompatible w₀ (⇑d ∘ ω.symm)
  · obtain ⟨w₀, hw₀, hc⟩ := h
    have hP : IsPOmegaPartition ω ⇑d :=
      (isPOmegaPartition_iff_existsUnique_mem_compatSet ω ⇑d).2 ⟨w₀, ⟨hw₀, hc⟩,
        fun w hw => (existsUnique_isCompatible (⇑d ∘ ω.symm)).unique hw.2 hc⟩
    rw [if_pos hP, sum_congr rfl fun w _ => if_congr
      ⟨fun hw => (existsUnique_isCompatible (⇑d ∘ ω.symm)).unique hw hc, fun hw => hw ▸ hc⟩
      rfl rfl, sum_ite_eq', if_pos hw₀]
  · have hP : ¬ IsPOmegaPartition ω ⇑d := fun hP => by
      obtain ⟨w, ⟨hw, hc⟩, -⟩ := (isPOmegaPartition_iff_existsUnique_mem_compatSet ω ⇑d).1 hP
      exact h ⟨w, hw, hc⟩
    rw [if_neg hP, sum_eq_zero fun w hw => if_neg fun hc => h ⟨w, hw, hc⟩]

omit [DecidableEq α] in
/-- Lemma 3.15.3 in the form used for counting: `σ` is a `(P,ω)`-partition iff `σ ∘ ω⁻¹` is
compatible with some `w ∈ L(P,ω)` (such a `w` is unique by Lemma 1.4.11). -/
private theorem isPOmegaPartition_iff_exists_isCompatible_comp_symm (ω : α ≃ Fin p)
    (σ : α → ℕ) :
    IsPOmegaPartition ω σ ↔ ∃ w ∈ jordanHolderSet ω, IsCompatible w (σ ∘ ω.symm) := by
  rw [isPOmegaPartition_iff_existsUnique_mem_compatSet]
  constructor
  · rintro ⟨w, ⟨hw, hc⟩, -⟩
    exact ⟨w, hw, hc⟩
  · rintro ⟨w, hw, hc⟩
    exact ⟨w, ⟨hw, hc⟩, fun w' hw' => (existsUnique_isCompatible _).unique hw'.2 hc⟩

/-- The functions of `T` compatible with some `w ∈ W` split as the disjoint union over `w ∈ W`
of the functions of `T` compatible with `w`. -/
private theorem card_filter_exists_isCompatible_eq_sum_card {n : ℕ}
    (W : Finset (Equiv.Perm (Fin n))) (T : Finset (Fin n → ℕ)) :
    #(T.filter fun f => ∃ w ∈ W, IsCompatible w f) = ∑ w ∈ W, #(T.filter (IsCompatible w)) := by
  classical
  rw [← card_biUnion]
  · congr 1
    ext f
    simp only [mem_filter, mem_biUnion]
    tauto
  · intro w _ w' _ hne
    rw [Function.onFun, disjoint_filter]
    intro f _ h h'
    exact hne ((existsUnique_isCompatible f).unique h h')

omit [DecidableEq α] in
/-- `a(n) = ∑_{w ∈ L(P,ω)} #{f ∈ A(w) : |f| = n}` (Lemma 3.15.3 for the partitions of `n`). -/
private theorem pOmegaCount_eq_sum_ncard_compatibleSet (ω : α ≃ Fin p) (n : ℕ) :
    pOmegaCount ω n =
      ∑ w ∈ jordanHolderSet ω, (compatibleSet w ∩ {f | ∑ i, f i = n}).ncard := by
  classical
  set T : Finset (Fin p → ℕ) :=
    (Fintype.piFinset fun _ => range (n + 1)).filter fun f => ∑ i, f i = n with hTdef
  have hT : ∀ f : Fin p → ℕ, f ∈ T ↔ ∑ i, f i = n := by
    intro f
    simp only [hTdef, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
    rintro rfl i
    exact Nat.lt_succ_of_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hw : ∀ w, compatibleSet w ∩ {f | ∑ i, f i = n} = ↑(T.filter (IsCompatible w)) := by
    intro w
    ext f
    simp only [compatibleSet, Set.mem_inter_iff, Set.mem_ofPred_eq, coe_filter, hT]
    exact and_comm
  simp_rw [hw, Set.ncard_coe_finset]
  rw [← card_filter_exists_isCompatible_eq_sum_card, pOmegaCount, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun σ _ => σ ∘ ω.symm) ?_ ?_ ?_
  · rintro σ ⟨hσ, hs⟩
    rw [coe_filter, Set.mem_ofPred_eq, hT]
    refine ⟨?_, (isPOmegaPartition_iff_exists_isCompatible_comp_symm ω σ).1 hσ⟩
    rw [← hs]
    exact Equiv.sum_comp ω.symm σ
  · intro a _ b _ h
    funext t
    simpa using congrFun h (ω t)
  · intro f hf
    rw [coe_filter, Set.mem_ofPred_eq, hT] at hf
    have hf' : (f ∘ ω) ∘ ω.symm = f := funext fun _ => by simp
    refine ⟨f ∘ ω, ⟨?_, ?_⟩, hf'⟩
    · rw [isPOmegaPartition_iff_exists_isCompatible_comp_symm, hf']
      exact hf.2
    · rw [← hf.1]
      exact Equiv.sum_comp ω f

omit [DecidableEq α] in
/-- Theorem 3.15.7, (3.63): `G_{P,ω}(x) = W_{P,ω}(x) / ((1 - x)(1 - x²) ⋯ (1 - x^p))`, with the
denominator cleared. -/
@[enumerative_combinatorics "thm_3_15_7"]
theorem pOmegaSeries_mul_prod (ω : α ≃ Fin p) :
    pOmegaSeries ω * ∏ i ∈ range p, (1 - PowerSeries.X ^ (i + 1)) =
      (pOmegaMajPoly ω : PowerSeries ℤ) := by
  have hG : pOmegaSeries ω = ∑ w ∈ jordanHolderSet ω,
      PowerSeries.mk (fun k => ((compatibleSet w ∩ {f | ∑ i, f i = k}).ncard : ℤ)) := by
    ext k
    simp only [pOmegaSeries, PowerSeries.coeff_mk, map_sum,
      pOmegaCount_eq_sum_ncard_compatibleSet, Nat.cast_sum]
  rw [hG, sum_mul]
  simp_rw [powerSeries_ncard_compatibleSet]
  rw [pOmegaMajPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]

/-- For a natural labeling, surjective order-preserving maps `P → s` correspond to surjective
`(P,ω)`-partitions `P → [s]` via `f ↦ s - f`. -/
private theorem numSurjOrderPreservingMaps_eq_pOmegaSurjCount
    {ω : α ≃ Fin p} (hω : StrictMono ω) (s : ℕ) :
    numSurjOrderPreservingMaps α s = pOmegaSurjCount ω s := by
  classical
  rw [numSurjOrderPreservingMaps, pOmegaSurjCount]
  refine Finset.card_bij (fun f _ t => s - (f t : ℕ)) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      isPOmegaPartition_iff_antitone_of_strictMono hω]
    refine ⟨fun t => ⟨by have := (f t).isLt; omega, by omega⟩, ?_, ?_⟩
    · exact fun a b hab => Nat.sub_le_sub_left (Fin.le_def.1 (hf.1 hab)) s
    · intro i hi
      obtain ⟨t, ht⟩ := hf.2 ⟨s - i, by omega⟩
      refine ⟨t, ?_⟩
      rw [ht]
      simp only
      omega
  · intro f _ g _ hfg
    funext t
    have h := congrFun hfg t
    have := (f t).isLt
    have := (g t).isLt
    exact Fin.ext (by omega)
  · intro σ hσ
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      isPOmegaPartition_iff_antitone_of_strictMono hω] at hσ
    obtain ⟨hmem, hanti, hsurj⟩ := hσ
    refine ⟨fun t => ⟨s - σ t, by have := hmem t; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun a b hab => ?_, fun j => ?_⟩
      · exact Fin.mk_le_mk.2 (Nat.sub_le_sub_left (hanti hab) s)
      · obtain ⟨t, ht⟩ := hsurj (s - j) (by have := j.isLt; omega)
        refine ⟨t, Fin.ext ?_⟩
        simp only [ht]
        have := j.isLt
        omega
    · funext t
      simp only
      have := hmem t
      omega

/-- For a natural labeling `ω`, the order polynomial `Ω_P` of Section 3.12 (counting
order-preserving maps `P → m`) is the `(P,ω)`-order polynomial `Ω_{P,ω}` (counting order-reversing
maps `P → [m]`). -/
@[enumerative_combinatorics "lem_3_15_p345_order_reversing"]
theorem orderPolynomial_eq_pOmegaOrderPoly {ω : α ≃ Fin p} (hω : StrictMono ω) :
    orderPolynomial α = pOmegaOrderPoly ω := by
  have hp : Fintype.card α = p := by rw [Fintype.card_congr ω, Fintype.card_fin]
  rw [orderPolynomial, pOmegaOrderPoly, hp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [numSurjOrderPreservingMaps_eq_pOmegaSurjCount hω]

/-- The rank `#{y ∈ T | y ≤ x}` of `x` in a finite set `T` of naturals. -/
private def rankInFinset (T : Finset ℕ) (x : ℕ) : ℕ := #(T.filter (· ≤ x))

private theorem rankInFinset_le_rankInFinset {T : Finset ℕ} {x y : ℕ} (h : x ≤ y) :
    rankInFinset T x ≤ rankInFinset T y :=
  Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h⟩

private theorem rankInFinset_lt_rankInFinset {T : Finset ℕ} {x y : ℕ} (hy : y ∈ T)
    (h : x < y) : rankInFinset T x < rankInFinset T y := by
  refine Finset.card_lt_card ⟨fun z hz => ?_, ?_⟩
  · simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans h.le⟩
  intro hsub
  have := Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hy, le_rfl⟩))
  omega

private theorem rankInFinset_le_iff {T : Finset ℕ} {x y : ℕ} (hx : x ∈ T) :
    rankInFinset T x ≤ rankInFinset T y ↔ x ≤ y :=
  ⟨fun h => not_lt.mp fun hlt => (rankInFinset_lt_rankInFinset hx hlt).not_ge h,
    rankInFinset_le_rankInFinset⟩

private theorem rankInFinset_injOn (T : Finset ℕ) : Set.InjOn (rankInFinset T) T :=
  fun _ hx _ hy h =>
    le_antisymm ((rankInFinset_le_iff hx).mp h.le) ((rankInFinset_le_iff hy).mp h.ge)

private theorem rankInFinset_mem_Icc {T : Finset ℕ} {x : ℕ} (hx : x ∈ T) :
    rankInFinset T x ∈ Icc 1 #T :=
  Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩,
    Finset.card_filter_le _ _⟩

private theorem image_rankInFinset (T : Finset ℕ) : T.image (rankInFinset T) = Icc 1 #T := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact rankInFinset_mem_Icc hx
  · rw [Finset.card_image_of_injOn (rankInFinset_injOn T), Nat.card_Icc, Nat.add_sub_cancel]

omit [Fintype α] [DecidableEq α] [DecidableLE α] in
private theorem isPOmegaPartition_rankInFinset_comp_iff (ω : α ≃ Fin p) {T : Finset ℕ}
    {σ : α → ℕ} (hσ : ∀ t, σ t ∈ T) :
    IsPOmegaPartition ω (rankInFinset T ∘ σ) ↔ IsPOmegaPartition ω σ := by
  have hlt : ∀ {x y : ℕ}, y ∈ T → (rankInFinset T x < rankInFinset T y ↔ x < y) := fun hy =>
    ⟨fun h => not_le.mp fun hle => (rankInFinset_le_rankInFinset hle).not_gt h,
      rankInFinset_lt_rankInFinset hy⟩
  simp only [IsPOmegaPartition, Antitone, Function.comp_apply,
    rankInFinset_le_iff (hσ _), hlt (hσ _)]

omit [DecidableLE α] in
open scoped Classical in
/-- The `(P,ω)`-partitions `P → [m]` with image a given `T ⊆ [m]` are counted by
`e_{P,ω}(#T)`. -/
private theorem card_filter_image_eq_pOmegaSurjCount (ω : α ≃ Fin p) {m : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Icc 1 m) :
    #(((Fintype.piFinset fun _ : α => Icc 1 m).filter fun σ => IsPOmegaPartition ω σ).filter
      fun σ => univ.image σ = T) = pOmegaSurjCount ω #T := by
  classical
  rw [pOmegaSurjCount]
  have hval : ∀ σ : α → ℕ, univ.image σ = T → ∀ t, σ t ∈ T := fun σ h t =>
    h ▸ Finset.mem_image_of_mem σ (Finset.mem_univ t)
  refine Finset.card_bij (fun σ _ => rankInFinset T ∘ σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hσ
    obtain ⟨⟨-, hP⟩, himg⟩ := hσ
    have hv := hval σ himg
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun t => rankInFinset_mem_Icc (hv t),
      (isPOmegaPartition_rankInFinset_comp_iff ω hv).mpr hP, fun i hi => ?_⟩
    rw [← image_rankInFinset] at hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    rw [← himg] at hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨t, rfl⟩
  · intro σ₁ h₁ σ₂ h₂ h
    simp only [Finset.mem_filter] at h₁ h₂
    exact funext fun t => rankInFinset_injOn T (hval σ₁ h₁.2 t) (hval σ₂ h₂.2 t) (congrFun h t)
  · intro τ hτ
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hτ
    obtain ⟨hmem, hP, hsurj⟩ := hτ
    have hex : ∀ t, ∃ x ∈ T, rankInFinset T x = τ t := fun t => by
      have := hmem t
      rw [← image_rankInFinset] at this
      simpa using this
    choose σ hσT hστ using hex
    have hcomp : rankInFinset T ∘ σ = τ := funext hστ
    refine ⟨σ, ?_, hcomp⟩
    have himg : univ.image σ = T := by
      refine Finset.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
        exact hσT t
      · obtain ⟨t, ht⟩ := hsurj _ (rankInFinset_mem_Icc hx)
        exact Finset.mem_image.mpr
          ⟨t, Finset.mem_univ _, rankInFinset_injOn T (hσT t) hx ((hστ t).trans ht)⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨⟨fun t => hT (hσT t), (isPOmegaPartition_rankInFinset_comp_iff ω hσT).mp
      (hcomp ▸ hP)⟩, himg⟩

omit [DecidableLE α] in
/-- There are no surjections from the `p`-element poset onto `[s]` for `s > p`. -/
private theorem pOmegaSurjCount_eq_zero_of_lt (ω : α ≃ Fin p) {s : ℕ} (hs : p < s) :
    pOmegaSurjCount ω s = 0 := by
  classical
  simp only [pOmegaSurjCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro σ - ⟨-, hsurj⟩
  have hsub : Icc 1 s ⊆ univ.image σ := fun i hi => by
    obtain ⟨t, rfl⟩ := hsurj i hi
    exact Finset.mem_image_of_mem σ (Finset.mem_univ t)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := (univ : Finset α)) (f := σ)
  rw [Nat.card_Icc, Finset.card_univ, Fintype.card_congr ω, Fintype.card_fin] at *
  omega

omit [DecidableLE α] in
/-- `Ω_{P,ω}(m) = ∑_{s=1}^{p} e_{P,ω}(s) (m choose s)` (the term `s = 0` vanishes unless
`p = 0`). -/
@[enumerative_combinatorics "lem_3_15_p345_order_choose"]
theorem pOmegaOrderCount_eq_sum_choose (ω : α ≃ Fin p) (m : ℕ) :
    pOmegaOrderCount ω m = ∑ s ∈ range (p + 1), pOmegaSurjCount ω s * m.choose s := by
  classical
  have hmaps : Set.MapsTo (fun σ : α → ℕ => univ.image σ)
      ↑((Fintype.piFinset fun _ : α => Icc 1 m).filter fun σ => IsPOmegaPartition ω σ)
      ↑(Icc 1 m).powerset := by
    intro σ hσ
    simp only [Finset.coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at hσ
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    exact hσ.1 t
  have hsum : pOmegaOrderCount ω m =
      ∑ s ∈ range (m + 1), pOmegaSurjCount ω s * m.choose s := by
    rw [pOmegaOrderCount, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl
      fun T hT => card_filter_image_eq_pOmegaSurjCount ω (Finset.mem_powerset.mp hT),
      Finset.sum_powerset_apply_card, Nat.card_Icc, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun s _ => by rw [smul_eq_mul, mul_comm]
  rw [hsum]
  have hext : ∀ n, m ≤ n → ∑ s ∈ range (m + 1), pOmegaSurjCount ω s * m.choose s =
      ∑ s ∈ range (n + 1), pOmegaSurjCount ω s * m.choose s := fun n hn =>
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun s _ hs => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hs; omega), mul_zero]
  have hext' : ∀ n, p ≤ n → ∑ s ∈ range (p + 1), pOmegaSurjCount ω s * m.choose s =
      ∑ s ∈ range (n + 1), pOmegaSurjCount ω s * m.choose s := fun n hn =>
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun s _ hs => by
      rw [pOmegaSurjCount_eq_zero_of_lt ω (by simp at hs; omega), zero_mul]
  rw [hext (max m p) (le_max_left _ _), hext' (max m p) (le_max_right _ _)]

omit [DecidableLE α] in
/-- The polynomial `Ω_{P,ω}` takes the values `Ω_{P,ω}(m)` at every `m ∈ ℕ`. -/
@[enumerative_combinatorics "lem_3_15_p345_order_poly_eval"]
theorem pOmegaOrderPoly_eval (ω : α ≃ Fin p) (m : ℕ) :
    (pOmegaOrderPoly ω).eval (m : ℚ) = pOmegaOrderCount ω m := by
  rw [pOmegaOrderCount_eq_sum_choose, pOmegaOrderPoly, Polynomial.eval_finsetSum]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have : (s.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- `Ω_{P,ω}(m) = ∑_{w ∈ L(P,ω)} #A_m(w)` (Lemma 3.15.3 for maps `P → [m]`). -/
@[enumerative_combinatorics "lem_3_15_p345_order_count_sum"]
theorem pOmegaOrderCount_eq_sum_card_compatibleSetBounded (ω : α ≃ Fin p) (m : ℕ) :
    pOmegaOrderCount ω m = ∑ w ∈ jordanHolderSet ω, #(compatibleSetBounded m w) := by
  classical
  simp only [compatibleSetBounded]
  rw [← card_filter_exists_isCompatible_eq_sum_card, pOmegaOrderCount]
  refine card_nbij' (fun σ => σ ∘ ω.symm) (fun f => f ∘ ω) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_coe, mem_filter, Fintype.mem_piFinset] at hσ ⊢
    exact ⟨fun i => hσ.1 _, (isPOmegaPartition_iff_exists_isCompatible_comp_symm ω σ).1 hσ.2⟩
  · intro f hf
    simp only [mem_coe, mem_filter, Fintype.mem_piFinset] at hf ⊢
    have hf' : (f ∘ ω) ∘ ω.symm = f := funext fun _ => by simp
    refine ⟨fun t => hf.1 _, ?_⟩
    rw [isPOmegaPartition_iff_exists_isCompatible_comp_symm, hf']
    exact hf.2
  · intro σ _
    funext t
    simp
  · intro f _
    funext i
    simp

/-- Theorem 3.15.8, (3.65): for `p ≥ 1`, `H_{P,ω}(x) = A_{P,ω}(x) / (1 - x)^{p+1}`, with the
denominator cleared. (False for the empty poset, where `H = 1/(1-x)` and `A = x`.) -/
@[enumerative_combinatorics "thm_3_15_8"]
theorem pOmegaOrderSeries_mul_one_sub_X_pow [Nonempty α] (ω : α ≃ Fin p) :
    pOmegaOrderSeries ω * (1 - PowerSeries.X) ^ (p + 1) =
      (pOmegaEulerianPoly ω : PowerSeries ℤ) := by
  have hp : p ≠ 0 := by
    rw [← Fintype.card_fin p, ← Fintype.card_congr ω]
    exact Fintype.card_ne_zero
  have h0 : ∀ w : Equiv.Perm (Fin p), compatibleSetBounded 0 w = ∅ := by
    intro w
    refine eq_empty_of_forall_notMem fun f hf => ?_
    have := Fintype.mem_piFinset.1 (mem_filter.1 hf).1 ⟨0, Nat.pos_of_ne_zero hp⟩
    simp at this
  have hH : pOmegaOrderSeries ω = ∑ w ∈ jordanHolderSet ω,
      PowerSeries.mk (fun m => if m = 0 then 0 else (#(compatibleSetBounded m w) : ℤ)) := by
    ext m
    simp only [pOmegaOrderSeries, PowerSeries.coeff_mk, map_sum,
      pOmegaOrderCount_eq_sum_card_compatibleSetBounded, Nat.cast_sum]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with hm
    · simp [hm, h0]
    · rfl
  rw [hH, sum_mul]
  simp_rw [powerSeries_card_compatibleSetBounded]
  rw [pOmegaEulerianPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]

end EnumerativeCombinatorics
