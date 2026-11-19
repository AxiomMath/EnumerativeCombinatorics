/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PPartition.Reciprocity
public import EnumerativeCombinatorics.Poset.Lattice.Basic

/-!
# (P,ω)-partitions: natural labelings

Section 3.15.4 of Stanley, *Enumerative Combinatorics* Vol. 1: the degree and leading coefficient
of `W_P` (Corollary 3.15.13), the `δ`-chain condition (Lemma 3.15.15, Theorem 3.15.16), the
`λ`-chain condition and gradedness (Lemma 3.15.17), and the values of the order polynomial at
negative integers (Corollary 3.15.18).

A natural labeling is `ω : α ≃ Fin p` with `StrictMono ω`. The map `σ ↦ σ' = σ + δ` of (3.70) is
`fun σ => σ + chainDepth`, and `θ_i` of Lemma 3.15.17 is its restriction to `A_i(P)`. "`P` is
graded" is `∃ n, IsGradedOfRank α n`, and `ℓ = posetLength α`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Polynomial

variable {α : Type*} [PartialOrder α] [Fintype α] {p : ℕ}

section Labeled

variable [DecidableEq α] [DecidableLE α]

omit [Fintype α] [DecidableEq α] [DecidableLE α] in
/-- A strict `P`-partition dominates `δ` pointwise. -/
theorem chainDepth_le_of_strictAnti {τ : α → ℕ} (hτ : StrictAnti τ) (t : α) :
    chainDepth t ≤ τ t := by
  suffices h : ∀ n, ∀ t, τ t = n → Order.coheight t ≤ n from
    ENat.toNat_le_of_le_natCast (h _ t rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht
    rw [Order.coheight_le_coe_iff]
    intro y hy
    have h1 : τ y < n := ht ▸ hτ hy
    exact (ih (τ y) h1 y rfl).trans_lt (by exact_mod_cast h1)

omit [Fintype α] [DecidableEq α] [DecidableLE α] in
/-- `δ` is itself a strict `P`-partition. -/
private theorem strictAnti_chainDepth_natLabelings [Finite α] :
    StrictAnti (chainDepth (α := α)) := by
  intro s t hst
  have h := Order.coheight_strictAnti hst (lt_top_iff_ne_top.2 (coheight_ne_top_of_finite_poset t))
  unfold chainDepth
  rw [← ENat.natCast_toNat (coheight_ne_top_of_finite_poset s),
    ← ENat.natCast_toNat (coheight_ne_top_of_finite_poset t)] at h
  exact_mod_cast h

omit [DecidableEq α] [DecidableLE α] in
/-- For a dual natural labeling there is no `(P,ω)`-partition of `n < δ(P)`. -/
private theorem pOmegaCount_eq_zero_of_strictAnti {ω : α ≃ Fin p} (hω : StrictAnti ω) {n : ℕ}
    (hn : n < totalChainDepth α) : pOmegaCount ω n = 0 := by
  have : {σ : α → ℕ | IsPOmegaPartition ω σ ∧ ∑ t, σ t = n} = ∅ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      isPOmegaPartition_iff_strictAnti_of_strictAnti hω]
    intro h hs
    have := Finset.sum_le_sum fun t (_ : t ∈ univ) => chainDepth_le_of_strictAnti h t
    unfold totalChainDepth at hn
    omega
  rw [pOmegaCount, this, Set.ncard_empty]

omit [DecidableEq α] [DecidableLE α] in
/-- For a dual natural labeling, `δ` is the only `(P,ω)`-partition of `δ(P)`. -/
private theorem pOmegaCount_totalChainDepth_of_strictAnti {ω : α ≃ Fin p} (hω : StrictAnti ω) :
    pOmegaCount ω (totalChainDepth α) = 1 := by
  have : {σ : α → ℕ | IsPOmegaPartition ω σ ∧ ∑ t, σ t = totalChainDepth α} = {chainDepth} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      isPOmegaPartition_iff_strictAnti_of_strictAnti hω]
    constructor
    · rintro ⟨h, hs⟩
      funext t
      exact (((Finset.sum_eq_sum_iff_of_le fun t _ => chainDepth_le_of_strictAnti h t).1
        hs.symm) t (mem_univ t)).symm
    · rintro rfl
      exact ⟨strictAnti_chainDepth_natLabelings, rfl⟩
  rw [pOmegaCount, this, Set.ncard_singleton]

omit [Fintype α] [DecidableEq α] [DecidableLE α] in
/-- The denominator `∏_{i<p} (1 - x^{i+1})` has constant term `1`. -/
private theorem constantCoeff_prod_one_sub_X_pow_natLabelings :
    PowerSeries.constantCoeff (∏ i ∈ range p, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ)) =
      1 := by
  simp [map_prod]

omit [DecidableEq α] in
/-- For a dual natural labeling, the lowest term of `W_{P,ω}` is `x^{δ(P)}`. -/
private theorem coeff_pOmegaMajPoly_of_strictAnti {ω : α ≃ Fin p} (hω : StrictAnti ω) {n : ℕ}
    (hn : n ≤ totalChainDepth α) :
    (pOmegaMajPoly ω).coeff n = if n = totalChainDepth α then 1 else 0 := by
  have hG : PowerSeries.X ^ totalChainDepth α ∣ pOmegaSeries ω := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [pOmegaSeries, PowerSeries.coeff_mk, pOmegaCount_eq_zero_of_strictAnti hω hm,
      Nat.cast_zero]
  obtain ⟨H, hH⟩ := hG
  have hH0 : PowerSeries.constantCoeff H = 1 := by
    have := congrArg (PowerSeries.coeff (totalChainDepth α)) hH
    rw [pOmegaSeries, PowerSeries.coeff_mk, pOmegaCount_totalChainDepth_of_strictAnti hω,
      PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff] at this
    exact_mod_cast this.symm
  have key := pOmegaSeries_mul_prod ω
  rw [hH, mul_assoc] at key
  have := congrArg (PowerSeries.coeff n) key
  rw [Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul'] at this
  rw [← this]
  split_ifs with h1 h2 h2
  · rw [h2, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hH0,
      constantCoeff_prod_one_sub_X_pow_natLabelings, mul_one]
  · omega
  · omega
  · rfl

omit [DecidableEq α] in
/-- `deg W_{P,ω} ≤ C(p,2)` for every labeling, since `maj(w) ≤ 1 + 2 + ⋯ + (p-1)`. -/
private theorem natDegree_pOmegaMajPoly_le_choose (ω : α ≃ Fin p) :
    (pOmegaMajPoly ω).natDegree ≤ p.choose 2 := by
  unfold pOmegaMajPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun w _ =>
    (Polynomial.natDegree_X_pow_le _).trans ?_
  unfold maj
  calc ∑ i ∈ descentSet ⇑w, i ≤ ∑ i ∈ range p, i :=
        Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.2 (bounds_of_mem_descentSet hi).2
    _ = p.choose 2 := by rw [Finset.sum_range_id, Nat.choose_two_right]

omit [DecidableEq α] in
/-- For a natural labeling, `δ(P) ≤ C(p,2)`, the coefficient of `x^{C(p,2) - δ(P)}` in `W_P` is
`1`, and all higher coefficients vanish. -/
private theorem coeff_pOmegaMajPoly_choose_sub {ω : α ≃ Fin p} (hω : StrictMono ω) :
    totalChainDepth α ≤ p.choose 2 ∧
      (pOmegaMajPoly ω).coeff (p.choose 2 - totalChainDepth α) = 1 ∧
      ∀ m, p.choose 2 - totalChainDepth α < m → (pOmegaMajPoly ω).coeff m = 0 := by
  have hω' := strictAnti_complLabeling hω
  have hrefl := pOmegaMajPoly_complLabeling ω
  have hδ1 : (pOmegaMajPoly (complLabeling ω)).coeff (totalChainDepth α) = 1 := by
    rw [coeff_pOmegaMajPoly_of_strictAnti hω' le_rfl, if_pos rfl]
  have hδ : totalChainDepth α ≤ p.choose 2 := by
    by_contra h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_pOmegaMajPoly_le_choose _).trans_lt (not_le.1 h))] at hδ1
    exact zero_ne_one hδ1
  refine ⟨hδ, ?_, fun m hm => ?_⟩
  · rwa [hrefl, coeff_reflect, revAt_le hδ] at hδ1
  · rcases lt_or_ge (p.choose 2) m with hmC | hmC
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_pOmegaMajPoly_le_choose _).trans_lt hmC)
    · have h0 := coeff_pOmegaMajPoly_of_strictAnti hω' (n := p.choose 2 - m) (by omega)
      rwa [if_neg (by omega), hrefl, coeff_reflect, revAt_le (by omega),
        Nat.sub_sub_self hmC] at h0

omit [DecidableEq α] in
/-- Corollary 3.15.13, first part: for a natural labeling, `deg W_P(x) = C(p,2) - δ(P)`. -/
@[enumerative_combinatorics "cor_3_15_13a"]
theorem natDegree_pOmegaMajPoly {ω : α ≃ Fin p} (hω : StrictMono ω) :
    (pOmegaMajPoly ω).natDegree = p.choose 2 - totalChainDepth α := by
  obtain ⟨-, h1, h2⟩ := coeff_pOmegaMajPoly_choose_sub hω
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 h2) (by simp [h1])

omit [DecidableEq α] in
/-- Corollary 3.15.13, second part: for a natural labeling, `W_P(x)` is monic. -/
@[enumerative_combinatorics "cor_3_15_13b"]
theorem monic_pOmegaMajPoly {ω : α ≃ Fin p} (hω : StrictMono ω) :
    (pOmegaMajPoly ω).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_pOmegaMajPoly hω]
  exact (coeff_pOmegaMajPoly_choose_sub hω).2.1

end Labeled

/-- In a finite poset, `δ(t)` is the coheight of `t`, as an extended natural number. -/
theorem coe_chainDepth_of_finite {β : Type*} [PartialOrder β] [Finite β] (t : β) :
    (chainDepth t : ℕ∞) = Order.coheight t :=
  ENat.natCast_toNat (coheight_ne_top_of_finite_poset t)

/-- In a finite poset, `s < t` implies `δ(t) + 1 ≤ δ(s)`. -/
theorem chainDepth_add_one_le_of_lt {β : Type*} [PartialOrder β] [Finite β] {s t : β}
    (h : s < t) : chainDepth t + 1 ≤ chainDepth s := by
  have := Order.coheight_add_one_le h
  rw [← coe_chainDepth_of_finite s, ← coe_chainDepth_of_finite t] at this
  exact_mod_cast this

omit [Fintype α] in
/-- (3.70): `σ ↦ σ' = σ + δ` maps the `P`-partitions injectively into the strict
`P`-partitions. -/
@[enumerative_combinatorics "lem_3_15_p349_shift_injective"]
theorem mapsTo_add_chainDepth [Finite α] :
    Set.MapsTo (fun σ : α → ℕ => σ + chainDepth) {σ | Antitone σ} {σ | StrictAnti σ} ∧
      Function.Injective (fun σ : α → ℕ => σ + chainDepth) := by
  refine ⟨fun σ hσ s t hst => ?_, fun σ ρ h => ?_⟩
  · have h1 : σ t ≤ σ s := hσ hst.le
    have h2 := chainDepth_add_one_le_of_lt hst
    simp only [Pi.add_apply]
    omega
  · funext u
    have := congrFun h u
    simp only [Pi.add_apply] at this
    omega

/-- In a finite poset, `δ` is antitone. -/
theorem chainDepth_anti_of_finite {β : Type*} [PartialOrder β] [Finite β] :
    Antitone (chainDepth : β → ℕ) := by
  intro s t h
  have := Order.coheight_anti h
  rw [← coe_chainDepth_of_finite s, ← coe_chainDepth_of_finite t] at this
  exact_mod_cast this

/-- In a finite poset, `δ(t) = 0` iff `t` is maximal. -/
theorem chainDepth_eq_zero_iff_isMax {β : Type*} [PartialOrder β] [Finite β] {t : β} :
    chainDepth t = 0 ↔ IsMax t := by
  rw [← Order.coheight_eq_zero, ← coe_chainDepth_of_finite]
  exact_mod_cast Iff.rfl

/-- In a finite poset, an element `s` with `δ(s) ≠ 0` is covered by some `t` with
`δ(s) = δ(t) + 1`. -/
theorem exists_covBy_chainDepth_eq {β : Type*} [PartialOrder β] [Finite β] (s : β)
    (hs : chainDepth s ≠ 0) : ∃ t, s ⋖ t ∧ chainDepth s = chainDepth t + 1 := by
  obtain ⟨-, h1 | ⟨y, hy, hy'⟩, h3⟩ :=
    Order.coheight_eq_coe_iff.1 (coe_chainDepth_of_finite s).symm
  · exact absurd h1 hs
  obtain ⟨z, hz, hzy⟩ := exists_covBy_le_of_lt hy
  refine ⟨z, hz, ?_⟩
  have a1 := Order.coheight_anti hzy
  have a2 := h3 z hz.lt
  rw [hy', ← coe_chainDepth_of_finite z] at a1
  rw [← coe_chainDepth_of_finite z] at a2
  have : chainDepth s - 1 ≤ chainDepth z := by exact_mod_cast a1
  have : chainDepth z < chainDepth s := by exact_mod_cast a2
  omega

/-- The coheight of an element of `Set.Ici s` is the same in `Set.Ici s` as in the ambient
poset. -/
theorem coheight_coe_Ici {β : Type*} [PartialOrder β] {s : β} (u : Set.Ici s) :
    Order.coheight u = Order.coheight (u : β) := by
  refine le_antisymm (Order.coheight_le_coheight_apply_of_strictMono
    (Subtype.val : Set.Ici s → β) (Subtype.strictMono_coe _) u) ?_
  refine Order.coheight_le_iff'.2 fun p hp => ?_
  let q : LTSeries (Set.Ici s) :=
    ⟨p.length, fun i => ⟨p i, le_trans u.2 (hp ▸ p.monotone (Fin.zero_le i))⟩,
      p.step⟩
  exact Order.length_le_coheight (p := q) (x := u) (Subtype.coe_le_coe.1 hp.symm.le)

/-- In a finite poset, `δ` of an element of `Set.Ici s` is the same in `Set.Ici s` as in the
ambient poset. -/
theorem chainDepth_coe_Ici {β : Type*} [PartialOrder β] [Finite β] {s : β} (u : Set.Ici s) :
    chainDepth u = chainDepth (u : β) := by
  have h := coheight_coe_Ici u
  rw [← coe_chainDepth_of_finite, ← coe_chainDepth_of_finite] at h
  exact_mod_cast h

/-- A cover in `Set.Ici s` is a cover in the ambient poset. -/
theorem covBy_coe_of_covBy_Ici {β : Type*} [PartialOrder β] {s : β} {u v : Set.Ici s}
    (h : u ⋖ v) : (u : β) ⋖ v :=
  ⟨h.lt, fun c huc hcv => h.2 (c := ⟨c, le_trans u.2 huc.le⟩) huc hcv⟩

omit [Fintype α] in
/-- `P` satisfies the `δ`-chain condition if and only if `δ(s) = δ(t) + 1` whenever `t`
covers `s`. -/
@[enumerative_combinatorics "lem_3_15_p350_delta_chain_cover"]
theorem deltaChainCondition_iff_covBy [Finite α] :
    DeltaChainCondition α ↔ ∀ s t : α, s ⋖ t → chainDepth s = chainDepth t + 1 := by
  constructor
  · intro h s t hst
    obtain ⟨n, hn⟩ := h s
    let s' : Set.Ici s := ⟨s, le_rfl⟩
    let t' : Set.Ici s := ⟨t, hst.le⟩
    have hmin : IsMin s' := fun b _ => b.2
    have hcov : s' ⋖ t' := ⟨hst.lt, fun c hsc hct => hst.2 (c := c) hsc hct⟩
    have hr := ((covBy_iff_lt_and_posetRank_eq ⟨n, hn⟩).1 hcov).2
    have hs0 : posetRank s' = 0 := posetRank_eq_zero_of_isMin hmin
    have h1 := hn.height_add_coheight s'
    have h2 := hn.height_add_coheight t'
    have ht1 : Order.height t' = 1 := by
      unfold posetRank at hr hs0
      rw [hs0] at hr
      rw [← ENat.natCast_toNat (height_ne_top_of_finite_poset t'), hr]
      rfl
    rw [Order.height_eq_zero.2 hmin, ← coe_chainDepth_of_finite, chainDepth_coe_Ici] at h1
    rw [ht1, ← coe_chainDepth_of_finite, chainDepth_coe_Ici] at h2
    have e1 : chainDepth s = n := by exact_mod_cast (zero_add _).symm.trans h1
    have e2 : 1 + chainDepth t = n := by exact_mod_cast h2
    omega
  · intro h t
    refine ⟨chainDepth t, ?_⟩
    have : Nonempty (Set.Ici t) := ⟨⟨t, le_rfl⟩⟩
    refine isGradedOfRank_of_rankFn_aux (fun u => chainDepth t - chainDepth (u : α))
      (fun u hu => ?_) (fun u v huv => ?_) (fun u hu => ?_)
    · have : (u : α) = t := le_antisymm (hu (b := ⟨t, le_rfl⟩) u.2) u.2
      simp [this]
    · have h1 := h _ _ (covBy_coe_of_covBy_Ici huv)
      have h2 := chainDepth_anti_of_finite u.2
      omega
    · have : IsMax (u : α) := fun b hb => hu (b := ⟨b, le_trans u.2 hb⟩) hb
      simp [chainDepth_eq_zero_iff_isMax.2 this]

omit [Fintype α] in
/-- If `σ ↦ σ + δ` maps the `P`-partitions onto the strict `P`-partitions, then `δ` drops by
one along every cover. -/
theorem chainDepth_eq_add_one_of_surjOn_add_chainDepth [Finite α]
    (hS : Set.SurjOn (fun σ : α → ℕ => σ + chainDepth) {σ | Antitone σ} {σ | StrictAnti σ})
    {s t : α} (hst : s ⋖ t) : chainDepth s = chainDepth t + 1 := by
  by_contra hne
  have h2 : chainDepth t + 2 ≤ chainDepth s := by
    have := chainDepth_add_one_le_of_lt hst.lt
    omega
  classical
  let e : α → ℕ := fun u => if s ≤ u ∧ u ≠ t then 0 else 1
  have hτ : StrictAnti (fun u => chainDepth u + e u) := by
    intro a b hab
    have h1 := chainDepth_add_one_le_of_lt hab
    simp only [e]
    split_ifs with hb'
    · omega
    · omega
    · rename_i ha'
      have hbt : b = t := by
        by_contra hbt
        exact hb' ⟨ha'.1.trans hab.le, hbt⟩
      subst hbt
      have has : a = s := by
        by_contra has
        exact hst.2 (lt_of_le_of_ne ha'.1 (Ne.symm has)) hab
      subst has
      omega
    · omega
  obtain ⟨σ, hσ, hστ⟩ := hS (show _ ∈ {σ : α → ℕ | StrictAnti σ} from hτ)
  have hs := congrFun hστ s
  have ht := congrFun hστ t
  have := (show Antitone σ from hσ) hst.le
  simp only [Pi.add_apply, e, le_rfl, true_and, hst.ne, ne_eq, not_true_eq_false,
    and_false, if_false, if_true, not_false_eq_true, hst.le] at hs ht
  omega

omit [Fintype α] in
/-- Lemma 3.15.15: `σ ↦ σ + δ` is a bijection from the `P`-partitions onto the strict
`P`-partitions if and only if `P` satisfies the `δ`-chain condition. -/
@[enumerative_combinatorics "lem_3_15_15"]
theorem bijOn_add_chainDepth_iff [Finite α] :
    Set.BijOn (fun σ : α → ℕ => σ + chainDepth) {σ | Antitone σ} {σ | StrictAnti σ} ↔
      DeltaChainCondition α := by
  rw [deltaChainCondition_iff_covBy]
  constructor
  · exact fun hb s t hst => chainDepth_eq_add_one_of_surjOn_add_chainDepth hb.surjOn hst
  · intro h
    refine ⟨mapsTo_add_chainDepth.1, mapsTo_add_chainDepth.2.injOn, fun τ hτ => ?_⟩
    have hτ' : StrictAnti τ := hτ
    have hge := chainDepth_le_of_strictAnti hτ'
    classical
    have := Fintype.ofFinite α
    let _ : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
    refine ⟨fun u => τ u - chainDepth u, ?_, ?_⟩
    · refine (antitone_iff_forall_covBy _).2 fun a b hab => ?_
      have h1 := h a b hab
      have h2 := hτ' hab.lt
      have h3 := hge b
      omega
    · funext u
      have := hge u
      simp only [Pi.add_apply]
      omega

/-- A nonempty finite poset graded of rank `n` has length `n`. -/
theorem IsGradedOfRank.posetLength_eq_of_finite {β : Type*} [PartialOrder β] [Finite β]
    [Nonempty β] {n : ℕ} (h : IsGradedOfRank β n) : posetLength β = n := by
  obtain ⟨t⟩ := ‹Nonempty β›
  obtain ⟨m, hm⟩ := (Set.toFinite (Set.univ : Set β)).exists_minimal ⟨t, trivial⟩
  have hmin : IsMin m := fun b hb => hm.2 trivial hb
  have hk : Order.krullDim β = n := by
    rw [Order.krullDim_eq_iSup_coheight]
    refine le_antisymm (iSup_le fun a => ?_) (le_iSup_of_le m ?_)
    · have := h.height_add_coheight a
      have : Order.coheight a ≤ n := this ▸ le_add_self
      exact_mod_cast this
    · have := h.height_add_coheight m
      rw [Order.height_eq_zero.2 hmin, zero_add] at this
      rw [this]
      rfl
  unfold posetLength
  rw [hk]
  rfl

omit [Fintype α] in
/-- A graded finite poset satisfies the `λ`-chain condition. -/
@[enumerative_combinatorics "lem_3_15_p350_graded_lambda"]
theorem IsGradedOfRank.lambdaChainCondition [Finite α] {n : ℕ} (h : IsGradedOfRank α n) :
    LambdaChainCondition α := by
  intro t
  have : Nonempty α := ⟨t⟩
  obtain ⟨M, hM, hsub⟩ :=
    (Set.subsingleton_singleton (a := t)).isChain (r := (· ≤ ·)).exists_maxChain
  exact ⟨M, hM.1, hsub rfl, by rw [h M hM, h.posetLength_eq_of_finite]⟩

/-- The Krull dimension of a finite poset is at most its cardinality. -/
theorem krullDim_le_card_of_fintype {β : Type*} [PartialOrder β] [Fintype β] :
    Order.krullDim β ≤ (Fintype.card β : ℕ) := by
  rw [Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun a => ?_
  have : Order.coheight a ≤ (Fintype.card β : ℕ) :=
    Order.coheight_le fun p _ => by exact_mod_cast p.length_lt_card.le
  exact_mod_cast this

/-- In a finite poset, `δ(t) ≤ ℓ(P)`. -/
theorem chainDepth_le_posetLength {β : Type*} [PartialOrder β] [Finite β] (t : β) :
    chainDepth t ≤ posetLength β := by
  have := Fintype.ofFinite β
  have h := Order.coheight_le_krullDim t
  rw [← coe_chainDepth_of_finite] at h
  have h2 := krullDim_le_card_of_fintype (β := β)
  unfold posetLength
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.1 (Order.krullDim_ne_bot_iff.2 ⟨t⟩)
  rw [← hk] at h h2 ⊢
  simp only [WithBot.unbotD_coe]
  have h' : (chainDepth t : ℕ∞) ≤ k := by exact_mod_cast h
  have h2' : k ≤ (Fintype.card β : ℕ∞) := by exact_mod_cast h2
  lift k to ℕ using (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h2')
  simpa using h'

section OrderRevMaps

variable [DecidableEq α]

/-- For every `i`, `θ_i(σ) = σ + δ` maps `A_i(P)` injectively into `Ā_{ℓ+i}(P)`. -/
@[enumerative_combinatorics "lem_3_15_p350_theta_injective"]
theorem mapsTo_orderRevMaps_add_chainDepth (i : ℕ) :
    Set.MapsTo (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α i)
        ↑(strictOrderRevMaps α (posetLength α + i)) ∧
      Set.InjOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α i) := by
  refine ⟨fun σ hσ => ?_, mapsTo_add_chainDepth.2.injOn⟩
  simp only [orderRevMaps, strictOrderRevMaps, Finset.coe_filter, Fintype.mem_piFinset,
    Finset.mem_Icc, Set.mem_ofPred_eq] at hσ ⊢
  refine ⟨fun u => ?_, mapsTo_add_chainDepth.1 hσ.2⟩
  have h1 := hσ.1 u
  have h2 := chainDepth_le_posetLength u
  simp only [Pi.add_apply]
  omega

/-! #### Auxiliary lemmas for Lemma 3.15.17

Write `ρ(t) = posetRank t` (the height of `t`) and `δ(t) = chainDepth t` (its coheight). The
λ-chain condition says exactly that `ρ(t) + δ(t) = ℓ` for every `t`; a strict `P`-partition
`τ : P → [m]` satisfies `δ(t) + 1 ≤ τ(t)` and `ρ(t) + τ(t) ≤ m`; and a graded poset is one with
`ρ + δ = ℓ` in which `δ` drops by one along covers. -/

section ThetaMap

open Order

/-- The height is bounded by any strictly monotone `ℕ`-valued function. -/
theorem height_le_of_strictMono {β : Type*} [PartialOrder β] [Finite β] (f : β → ℕ)
    (hf : StrictMono f) (x : β) : height x ≤ f x := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    rw [Order.height_le_coe_iff]
    exact fun y hy => (ih y hy).trans_lt (by exact_mod_cast hf hy)

/-- The coheight is bounded by any strictly antitone `ℕ`-valued function. -/
theorem coheight_le_of_strictAnti {β : Type*} [PartialOrder β] [Finite β] (f : β → ℕ)
    (hf : StrictAnti f) (x : β) : coheight x ≤ f x := by
  induction x using WellFoundedGT.induction with
  | _ x ih =>
    rw [Order.coheight_le_coe_iff]
    exact fun y hy => (ih y hy).trans_lt (by exact_mod_cast hf hy)

omit [DecidableEq α] [Fintype α] in
/-- In a finite poset, the coheight of `t` is `chainDepth t`. -/
theorem coheight_eq_chainDepth [Finite α] (t : α) : coheight t = chainDepth t :=
  (coe_chainDepth_of_finite t).symm

omit [DecidableEq α] [Fintype α] in
/-- In a finite poset, the height of `t` is `posetRank t`. -/
theorem height_eq_posetRank [Finite α] (t : α) : height t = posetRank t :=
  (ENat.natCast_toNat (height_ne_top_of_finite_poset t)).symm

omit [DecidableEq α] [Fintype α] in
/-- `chainDepth` is strictly antitone: `s < t` implies `chainDepth t < chainDepth s`. -/
theorem chainDepth_lt_of_lt [Finite α] {s t : α} (h : s < t) : chainDepth t < chainDepth s :=
  chainDepth_add_one_le_of_lt h

omit [DecidableEq α] [Fintype α] in
/-- `chainDepth` is antitone: `s ≤ t` implies `chainDepth t ≤ chainDepth s`. -/
theorem chainDepth_le_of_le [Finite α] {s t : α} (h : s ≤ t) : chainDepth t ≤ chainDepth s :=
  chainDepth_anti_of_finite h

omit [DecidableEq α] [Fintype α] in
/-- `posetRank` is strictly monotone: `s < t` implies `posetRank s < posetRank t`. -/
theorem posetRank_lt_of_lt [Finite α] {s t : α} (h : s < t) : posetRank s < posetRank t := by
  have := Order.height_add_one_le h
  rw [height_eq_posetRank, height_eq_posetRank] at this
  exact_mod_cast this

omit [DecidableEq α] [Fintype α] in
/-- The Krull dimension of a finite nonempty poset is its length `posetLength α`. -/
theorem krullDim_eq_posetLength [Finite α] [Nonempty α] : krullDim α = posetLength α := by
  have := Fintype.ofFinite α
  have hle : krullDim α ≤ Fintype.card α :=
    iSup_le fun p => by exact_mod_cast p.length_lt_card.le
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.1
    (Order.krullDim_eq_bot_iff.not.2 (not_isEmpty_of_nonempty α))
  rw [← hk] at hle
  rw [posetLength, ← hk]
  have hk' : k ≠ ⊤ := by
    rintro rfl
    have : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((Fintype.card α : ℕ∞) : WithBot ℕ∞) := by
      exact_mod_cast hle
    rw [WithBot.coe_le_coe] at this
    simp at this
  rw [WithBot.unbotD_coe]
  lift k to ℕ using hk'
  simp

omit [DecidableEq α] [Fintype α] in
/-- `ρ(t) ≤ ℓ`: the height of every element is at most the length of the poset. -/
theorem posetRank_le_posetLength [Finite α] (t : α) : posetRank t ≤ posetLength α := by
  have : Nonempty α := ⟨t⟩
  have h := Order.height_le_krullDim t
  rw [krullDim_eq_posetLength, height_eq_posetRank] at h
  exact_mod_cast h

omit [DecidableEq α] [Fintype α] in
/-- `ρ(t) + δ(t) ≤ ℓ`: a longest chain ending at `t` followed by a longest chain starting at
`t` is a chain of `P`. -/
theorem posetRank_add_chainDepth_le [Finite α] (t : α) :
    posetRank t + chainDepth t ≤ posetLength α := by
  have : Nonempty α := ⟨t⟩
  obtain ⟨p, hpl, hpn⟩ := Order.exists_series_of_height_eq_coe t (height_eq_posetRank t)
  obtain ⟨q, hqh, hqn⟩ := Order.exists_series_of_coheight_eq_coe t (coheight_eq_chainDepth t)
  have h := LTSeries.length_le_krullDim (p.smash q (hpl.trans hqh.symm))
  rw [krullDim_eq_posetLength, RelSeries.smash_length, hpn, hqn] at h
  exact_mod_cast h

omit [DecidableEq α] [Fintype α] in
/-- (Lower) A strictly order-reversing `τ ≥ 1` satisfies `δ(t) + 1 ≤ τ(t)`. -/
theorem chainDepth_add_one_le_of_strictAnti [Finite α] {τ : α → ℕ} (hτ : StrictAnti τ)
    (h1 : ∀ t, 1 ≤ τ t) (t : α) : chainDepth t + 1 ≤ τ t := by
  have h := coheight_le_of_strictAnti (fun u => τ u - 1) (fun a b hab => by
    have := hτ hab
    have := h1 a
    have := h1 b
    dsimp only
    omega) t
  rw [coheight_eq_chainDepth] at h
  have h' : chainDepth t ≤ τ t - 1 := by exact_mod_cast h
  have := h1 t
  omega

omit [DecidableEq α] [Fintype α] in
/-- (Upper) A strictly order-reversing `τ ≤ m` satisfies `ρ(t) + τ(t) ≤ m`. -/
theorem posetRank_add_le_of_strictAnti [Finite α] {τ : α → ℕ} {m : ℕ} (hτ : StrictAnti τ)
    (hm : ∀ t, τ t ≤ m) (t : α) : posetRank t + τ t ≤ m := by
  have h := height_le_of_strictMono (fun u => m - τ u) (fun a b hab => by
    have := hτ hab
    have := hm a
    have := hm b
    dsimp only
    omega) t
  rw [height_eq_posetRank] at h
  have h' : posetRank t ≤ m - τ t := by exact_mod_cast h
  have := hm t
  omega

/-- `σ ∈ A_m(P)` iff `σ` is order-reversing with values in `[1, m]`. -/
theorem mem_orderRevMaps {m : ℕ} {σ : α → ℕ} :
    σ ∈ orderRevMaps α m ↔ (∀ t, 1 ≤ σ t ∧ σ t ≤ m) ∧ Antitone σ := by
  simp [orderRevMaps]

/-- `σ ∈ Ā_m(P)` iff `σ` is strictly order-reversing with values in `[1, m]`. -/
theorem mem_strictOrderRevMaps {m : ℕ} {σ : α → ℕ} :
    σ ∈ strictOrderRevMaps α m ↔ (∀ t, 1 ≤ σ t ∧ σ t ≤ m) ∧ StrictAnti σ := by
  simp [strictOrderRevMaps]

omit [DecidableEq α] [Fintype α] in
/-- The λ-chain condition gives `ℓ ≤ ρ(t) + δ(t)`: split a chain of `ℓ + 1` elements through
`t` into the elements below `t`, `t` itself and the elements above `t`. -/
theorem posetLength_le_of_lambdaChainCondition [Finite α] (h : LambdaChainCondition α) (t : α) :
    posetLength α ≤ posetRank t + chainDepth t := by
  obtain ⟨C, hC, htC, hcard⟩ := h t
  have hsub : C ⊆ (C ∩ Set.Iio t) ∪ {t} ∪ (C ∩ Set.Ioi t) := by
    intro c hc
    rcases eq_or_ne c t with rfl | hne
    · exact Or.inl (Or.inr rfl)
    rcases hC.total hc htC with h | h
    · exact Or.inl (Or.inl ⟨hc, lt_of_le_of_ne h hne⟩)
    · exact Or.inr ⟨hc, lt_of_le_of_ne h hne.symm⟩
  have hlow : (C ∩ Set.Iio t).encard ≤ height t :=
    encard_le_height_of_isChain_of_forall_lt (Set.toFinite _)
      (hC.mono Set.inter_subset_left) fun d hd => hd.2
  have hup : (C ∩ Set.Ioi t).encard ≤ coheight t := by
    rw [← Order.height_toDual]
    exact encard_le_height_of_isChain_of_forall_lt (α := αᵒᵈ) (Set.toFinite _)
      (hC.mono Set.inter_subset_left).symm fun d hd => hd.2
  have h : ((posetLength α : ℕ) : ℕ∞) + 1 ≤ (posetRank t : ℕ∞) + 1 + chainDepth t := by
    rw [← height_eq_posetRank, ← coheight_eq_chainDepth, ← hcard]
    calc C.encard ≤ _ := Set.encard_le_encard hsub
      _ ≤ ((C ∩ Set.Iio t) ∪ {t}).encard + (C ∩ Set.Ioi t).encard := Set.encard_union_le _ _
      _ ≤ (C ∩ Set.Iio t).encard + ({t} : Set α).encard + (C ∩ Set.Ioi t).encard := by
        gcongr
        exact Set.encard_union_le _ _
      _ ≤ _ := by
        rw [Set.encard_singleton]
        gcongr
  have : posetLength α + 1 ≤ posetRank t + 1 + chainDepth t := by exact_mod_cast h
  omega

omit [DecidableEq α] [Fintype α] in
/-- If `ρ(t) + δ(t) = ℓ` for every `t`, then `P` satisfies the λ-chain condition: a longest
chain ending at `t` followed by a longest chain starting at `t` has `ℓ + 1` elements. -/
theorem lambdaChainCondition_of_forall_eq [Finite α]
    (h : ∀ t : α, posetRank t + chainDepth t = posetLength α) : LambdaChainCondition α := by
  intro t
  obtain ⟨p, hpl, hpn⟩ := Order.exists_series_of_height_eq_coe t (height_eq_posetRank t)
  obtain ⟨q, hqh, hqn⟩ := Order.exists_series_of_coheight_eq_coe t (coheight_eq_chainDepth t)
  let r := p.smash q (hpl.trans hqh.symm)
  refine ⟨Set.range r, (LTSeries.strictMono r).monotone.isChain_range, ?_, ?_⟩
  · by_cases hq : q.length = 0
    · have hql : q.last = q.head := congrArg q.toFun (Fin.ext (by simp [hq]))
      have := r.last_mem
      rw [RelSeries.last_smash, hql, hqh] at this
      exact RelSeries.mem_def.1 this
    · refine ⟨(Fin.natAdd p.length (⟨0, Nat.pos_of_ne_zero hq⟩ : Fin q.length)).castSucc, ?_⟩
      have := RelSeries.smash_natAdd (hpl.trans hqh.symm) (⟨0, Nat.pos_of_ne_zero hq⟩ : Fin _)
      exact this.trans hqh
  · rw [← Set.image_univ, (LTSeries.strictMono r).injective.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, RelSeries.smash_length, hpn, hqn]
    exact_mod_cast congrArg (· + 1) (h t)

/-- If `θ_1` maps `A_1(P)` onto `Ā_{ℓ+1}(P)`, then `ρ(t) + δ(t) = ℓ` for every `t`: apply
surjectivity to the strict `P`-partition `ℓ + 1 - ρ`. -/
theorem posetRank_add_chainDepth_eq_of_surjOn_one
    (hS : Set.SurjOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α 1)
      ↑(strictOrderRevMaps α (posetLength α + 1))) (t : α) :
    posetRank t + chainDepth t = posetLength α := by
  have hτ : (fun u => posetLength α + 1 - posetRank u) ∈
      strictOrderRevMaps α (posetLength α + 1) := by
    rw [mem_strictOrderRevMaps]
    refine ⟨fun u => ?_, fun a b hab => ?_⟩
    · have := posetRank_le_posetLength u
      omega
    · have := posetRank_lt_of_lt hab
      have := posetRank_le_posetLength b
      dsimp only
      omega
  obtain ⟨σ, hσ, hστ⟩ := hS hτ
  rw [Finset.mem_coe, mem_orderRevMaps] at hσ
  have e := congrFun hστ t
  have := hσ.1 t
  have := posetRank_le_posetLength t
  simp only [Pi.add_apply] at e
  omega

/-- If `ρ(t) + δ(t) = ℓ` for every `t`, then `θ_1` is a bijection: every `τ ∈ Ā_{ℓ+1}(P)` is
squeezed to `1 + δ` by (Lower) and (Upper). -/
theorem bijOn_one_of_forall_eq (h : ∀ t : α, posetRank t + chainDepth t = posetLength α) :
    Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α 1)
      ↑(strictOrderRevMaps α (posetLength α + 1)) := by
  obtain ⟨hm, hi⟩ := mapsTo_orderRevMaps_add_chainDepth (α := α) 1
  refine ⟨hm, hi, fun τ hτ => ⟨fun _ => 1, ?_, funext fun t => ?_⟩⟩
  · rw [Finset.mem_coe, mem_orderRevMaps]
    exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ _ => le_rfl⟩
  · rw [Finset.mem_coe, mem_strictOrderRevMaps] at hτ
    have := chainDepth_add_one_le_of_strictAnti hτ.2 (fun u => (hτ.1 u).1) t
    have := posetRank_add_le_of_strictAnti hτ.2 (fun u => (hτ.1 u).2) t
    have := h t
    simp only [Pi.add_apply]
    omega

omit [DecidableEq α] [Fintype α] in
/-- On a finite poset, a function that decreases weakly along covers is antitone. -/
theorem antitone_of_covBy [Finite α] {f : α → ℕ} (h : ∀ s t : α, s ⋖ t → f t ≤ f s) :
    Antitone f := by
  have key : ∀ a b : α, a ≤ b → f b ≤ f a := by
    intro a
    induction a using WellFoundedGT.induction with
    | _ a ih =>
      intro b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      obtain ⟨c, hac, hcb⟩ := exists_covBy_le_of_lt hlt
      exact (ih c hac.lt b hcb).trans (h a c hac)
  exact key

/-- If `ρ(t) + δ(t) = ℓ` for every `t` and `δ` drops by one along covers, then every `θ_i` is a
bijection: the preimage of `τ` is `τ - δ`. -/
theorem bijOn_of_forall_eq_of_covBy (h : ∀ t : α, posetRank t + chainDepth t = posetLength α)
    (hc : ∀ s t : α, s ⋖ t → chainDepth s = chainDepth t + 1) (i : ℕ) :
    Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α i)
      ↑(strictOrderRevMaps α (posetLength α + i)) := by
  obtain ⟨hm, hi⟩ := mapsTo_orderRevMaps_add_chainDepth (α := α) i
  refine ⟨hm, hi, fun τ hτ => ?_⟩
  rw [Finset.mem_coe, mem_strictOrderRevMaps] at hτ
  have hlow := chainDepth_add_one_le_of_strictAnti hτ.2 (fun u => (hτ.1 u).1)
  have hup := posetRank_add_le_of_strictAnti hτ.2 (fun u => (hτ.1 u).2)
  refine ⟨τ - chainDepth, ?_, funext fun t => ?_⟩
  · rw [Finset.mem_coe, mem_orderRevMaps]
    refine ⟨fun t => ?_, antitone_of_covBy fun s t hst => ?_⟩
    · have := hlow t
      have := hup t
      have := h t
      simp only [Pi.sub_apply]
      omega
    · have := hc s t hst
      have := hτ.2 hst.lt
      have := hlow t
      simp only [Pi.sub_apply]
      omega
  · have := hlow t
    simp only [Pi.add_apply, Pi.sub_apply]
    omega

/-- If `θ_2` maps `A_2(P)` onto `Ā_{ℓ+2}(P)`, then `δ(s) = δ(t) + 1` whenever `t` covers `s`.
Otherwise `δ(s) ≥ δ(t) + 2`, and with `λ(u)` the length of the longest chain from `u` to `t`,
`τ(u) = 1 + max(δ(u), δ(t) + 1 + λ(u))` for `u ≤ t` and `τ(u) = 1 + δ(u)` otherwise is a strict
`P`-partition with `τ(s) - δ(s) = 1 < 2 = τ(t) - δ(t)`, so `τ - δ` is not order-reversing. -/
theorem chainDepth_eq_add_one_of_surjOn_two
    (hS : Set.SurjOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α 2)
      ↑(strictOrderRevMaps α (posetLength α + 2))) {s t : α} (hst : s ⋖ t) :
    chainDepth s = chainDepth t + 1 := by
  classical
  have h1 := chainDepth_lt_of_lt hst.lt
  by_contra hne
  have h2 : chainDepth t + 2 ≤ chainDepth s := by omega
  have hcoh : ∀ x : Set.Iic t, coheight x = (coheight x).toNat := fun x =>
    (ENat.natCast_toNat (coheight_ne_top_of_finite_poset x)).symm
  let lam : α → ℕ := fun u => if h : u ≤ t then (coheight (⟨u, h⟩ : Set.Iic t)).toNat else 0
  have L1 : lam t = 0 := by
    simp only [lam, dif_pos le_rfl]
    rw [Order.coheight_eq_zero.2 fun (y : Set.Iic t) _ => y.2]
    rfl
  have L2 : lam s ≤ 1 := by
    simp only [lam, dif_pos hst.le]
    have : coheight (⟨s, hst.le⟩ : Set.Iic t) ≤ (1 : ℕ) := by
      rw [Order.coheight_le_coe_iff]
      intro y hy
      have hyt : (y : α) = t :=
        (eq_or_lt_of_le y.2).elim id fun h => absurd h (hst.2 hy)
      rw [Order.coheight_eq_zero.2 fun (z : Set.Iic t) _ => by
        change (z : α) ≤ y
        rw [hyt]
        exact z.2]
      exact zero_lt_one
    rw [hcoh] at this
    exact_mod_cast this
  have L3 : ∀ u w (hw : w ≤ t), u < w → lam w + 1 ≤ lam u := by
    intro u w hw huw
    simp only [lam, dif_pos hw, dif_pos (huw.le.trans hw)]
    have := Order.coheight_add_one_le
      (show (⟨u, huw.le.trans hw⟩ : Set.Iic t) < ⟨w, hw⟩ from huw)
    rw [hcoh ⟨w, hw⟩, hcoh ⟨u, huw.le.trans hw⟩] at this
    exact_mod_cast this
  have L4 : ∀ u (hu : u ≤ t), lam u + chainDepth t ≤ chainDepth u := by
    intro u hu
    simp only [lam, dif_pos hu]
    have h := coheight_le_of_strictAnti (fun x : Set.Iic t => chainDepth (x : α) - chainDepth t)
      (fun x y hxy => by
        have := chainDepth_lt_of_lt (show (x : α) < y from hxy)
        have := chainDepth_le_of_le y.2
        dsimp only
        omega) ⟨u, hu⟩
    rw [hcoh] at h
    have h' : (coheight (⟨u, hu⟩ : Set.Iic t)).toNat ≤ chainDepth u - chainDepth t := by
      exact_mod_cast h
    have := chainDepth_le_of_le hu
    omega
  let τ : α → ℕ := fun u =>
    if u ≤ t then 1 + max (chainDepth u) (chainDepth t + 1 + lam u) else 1 + chainDepth u
  have hτ : τ ∈ strictOrderRevMaps α (posetLength α + 2) := by
    rw [mem_strictOrderRevMaps]
    refine ⟨fun u => ?_, fun a b hab => ?_⟩
    · have := chainDepth_le_posetLength u
      by_cases hu : u ≤ t
      · have := L4 u hu
        simp only [τ, if_pos hu]
        omega
      · simp only [τ, if_neg hu]
        omega
    · have hd := chainDepth_lt_of_lt hab
      by_cases hb : b ≤ t
      · have := L3 a b hb hab
        simp only [τ, if_pos hb, if_pos (hab.le.trans hb)]
        omega
      · by_cases ha : a ≤ t
        · simp only [τ, if_pos ha, if_neg hb]
          omega
        · simp only [τ, if_neg ha, if_neg hb]
          omega
  obtain ⟨σ, hσ, hστ⟩ := hS hτ
  rw [Finset.mem_coe, mem_orderRevMaps] at hσ
  have es := congrFun hστ s
  have et := congrFun hστ t
  simp only [Pi.add_apply, τ, if_pos hst.le, if_pos le_rfl, L1] at es et
  have := hσ.2 hst.le
  omega

omit [DecidableEq α] [Fintype α] in
/-- A graded poset has `ρ(t) + δ(t) = ℓ` for every `t`, and `δ` drops by one along covers. -/
theorem forall_eq_and_covBy_of_isGradedOfRank [Finite α] {n : ℕ} (h : IsGradedOfRank α n) :
    (∀ t : α, posetRank t + chainDepth t = posetLength α) ∧
      ∀ s t : α, s ⋖ t → chainDepth s = chainDepth t + 1 := by
  have hn : ∀ t : α, posetRank t + chainDepth t = n := fun t => by
    have := h.height_add_coheight t
    rw [height_eq_posetRank, coheight_eq_chainDepth] at this
    exact_mod_cast this
  obtain ⟨t⟩ := (isGradedOfRank_iff.1 h).1
  have : Nonempty α := ⟨t⟩
  have hℓ : posetLength α = n := by
    have h1 := posetRank_add_chainDepth_le t
    have h2 : posetLength α ≤ n := by
      have : krullDim α ≤ n := iSup_le fun p => by exact_mod_cast length_le_of_isGradedOfRank h p
      rw [krullDim_eq_posetLength] at this
      exact_mod_cast this
    have := hn t
    omega
  refine ⟨fun u => (hn u).trans hℓ.symm, fun a b hab => ?_⟩
  have := ((covBy_iff_lt_and_posetRank_eq ⟨n, h⟩).1 hab).2
  have := hn a
  have := hn b
  omega

omit [DecidableEq α] [Fintype α] in
/-- If `ρ(t) + δ(t) = ℓ` for every `t` and `δ` drops by one along covers, then a nonempty `P` is
graded of rank `ℓ`. -/
theorem isGradedOfRank_of_forall_eq_of_covBy [Finite α] [Nonempty α]
    (h : ∀ t : α, posetRank t + chainDepth t = posetLength α)
    (hc : ∀ s t : α, s ⋖ t → chainDepth s = chainDepth t + 1) :
    IsGradedOfRank α (posetLength α) :=
  isGradedOfRank_of_rankFn_aux posetRank (fun _ hs => posetRank_eq_zero_of_isMin hs)
    (fun s t hst => by
      have := hc s t hst
      have := h s
      have := h t
      omega)
    (fun s hs => by
      have : chainDepth s = 0 := by simp [chainDepth, Order.coheight_eq_zero.2 hs]
      have := h s
      omega)

end ThetaMap

/-- Lemma 3.15.17(a): `θ_1 : A_1(P) → Ā_{ℓ+1}(P)` is a bijection if and only if `P` satisfies
the `λ`-chain condition. -/
@[enumerative_combinatorics "lem_3_15_17a"]
theorem bijOn_orderRevMaps_one_iff :
    Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α 1)
        ↑(strictOrderRevMaps α (posetLength α + 1)) ↔
      LambdaChainCondition α := by
  refine ⟨fun hB => lambdaChainCondition_of_forall_eq
    (posetRank_add_chainDepth_eq_of_surjOn_one hB.surjOn), fun hL => ?_⟩
  exact bijOn_one_of_forall_eq fun t => le_antisymm
    (posetRank_add_chainDepth_le t) (posetLength_le_of_lambdaChainCondition hL t)

/-- Lemma 3.15.17(b): for nonempty `P`, `θ_1` and `θ_2` are both bijections if and only if `P` is
graded. (The empty poset is not graded in the sense of `IsGradedOfRank`, while both maps are
bijections.) -/
@[enumerative_combinatorics "lem_3_15_17b"]
theorem bijOn_orderRevMaps_one_two_iff [Nonempty α] :
    (Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α 1)
        ↑(strictOrderRevMaps α (posetLength α + 1)) ∧
      Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α 2)
        ↑(strictOrderRevMaps α (posetLength α + 2))) ↔
      ∃ n, IsGradedOfRank α n := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨posetLength α, isGradedOfRank_of_forall_eq_of_covBy
    (posetRank_add_chainDepth_eq_of_surjOn_one h1.surjOn)
    fun _ _ hst => chainDepth_eq_add_one_of_surjOn_two h2.surjOn hst⟩, ?_⟩
  rintro ⟨n, h⟩
  obtain ⟨hr, hc⟩ := forall_eq_and_covBy_of_isGradedOfRank h
  exact ⟨bijOn_of_forall_eq_of_covBy hr hc 1, bijOn_of_forall_eq_of_covBy hr hc 2⟩

/-- Lemma 3.15.17(b), last sentence: if `P` is graded, then `θ_i` is a bijection for every
`i ∈ ℙ`. -/
@[enumerative_combinatorics "lem_3_15_17b_all"]
theorem bijOn_orderRevMaps_of_isGradedOfRank {n : ℕ} (h : IsGradedOfRank α n) {i : ℕ}
    (hi : 1 ≤ i) :
    Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α i)
      ↑(strictOrderRevMaps α (posetLength α + i)) := by
  -- the argument works for every `i`; `1 ≤ i` is only used to write `i = k + 1`
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨hr, hc⟩ := forall_eq_and_covBy_of_isGradedOfRank h
  exact bijOn_of_forall_eq_of_covBy hr hc (k + 1)

end OrderRevMaps

/-- `σ ↦ σ + δ` is a bijection from the `P`-partitions onto the strict `P`-partitions if and only
if, for every `m`, there are as many `P`-partitions of `m` as strict `P`-partitions of
`m + δ(P)`. -/
private theorem bijOn_add_chainDepth_iff_ncard_eq :
    Set.BijOn (fun σ : α → ℕ => σ + chainDepth) {σ | Antitone σ} {σ | StrictAnti σ} ↔
      ∀ m, {σ : α → ℕ | Antitone σ ∧ ∑ t, σ t = m}.ncard =
        {τ : α → ℕ | StrictAnti τ ∧ ∑ t, τ t = m + totalChainDepth α}.ncard := by
  classical
  have hinj : Function.Injective fun σ : α → ℕ => σ + chainDepth := add_left_injective _
  have hsum : ∀ σ : α → ℕ, ∑ t, (σ + chainDepth (α := α)) t = ∑ t, σ t + totalChainDepth α :=
    fun σ => by simp [Finset.sum_add_distrib, totalChainDepth]
  have himg : ∀ m, (fun σ : α → ℕ => σ + chainDepth) '' {σ | Antitone σ ∧ ∑ t, σ t = m} ⊆
      {τ | StrictAnti τ ∧ ∑ t, τ t = m + totalChainDepth α} := by
    rintro m _ ⟨σ, ⟨hσ, hs⟩, rfl⟩
    exact ⟨hσ.add_strictAnti strictAnti_chainDepth_natLabelings, by rw [hsum, hs]⟩
  have hfin : ∀ n, {τ : α → ℕ | StrictAnti τ ∧ ∑ t, τ t = n}.Finite := fun n =>
    (Fintype.piFinset fun _ : α => range (n + 1)).finite_toSet.subset fun τ ⟨_, hs⟩ => by
      rw [mem_coe, Fintype.mem_piFinset]
      intro t
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (τ i)) (mem_univ t)
      rw [mem_range]
      omega
  constructor
  · intro hb m
    rw [← Set.ncard_image_of_injective _ hinj]
    congr 1
    refine (himg m).antisymm ?_
    rintro τ ⟨hτ, hs⟩
    obtain ⟨σ, hσ, rfl⟩ := hb.surjOn hτ
    exact ⟨σ, ⟨hσ, by rw [hsum] at hs; omega⟩, rfl⟩
  · intro hc
    refine ⟨fun σ hσ => hσ.add_strictAnti strictAnti_chainDepth_natLabelings, hinj.injOn, ?_⟩
    intro τ hτ
    have hle := Finset.sum_le_sum fun t (_ : t ∈ univ) => chainDepth_le_of_strictAnti hτ t
    have heq := Set.eq_of_subset_of_ncard_le (himg (∑ t, τ t - totalChainDepth α))
      (by rw [Set.ncard_image_of_injective _ hinj, hc]) (hfin _)
    have hmem : τ ∈ {τ : α → ℕ | StrictAnti τ ∧
        ∑ t, τ t = (∑ t, τ t - totalChainDepth α) + totalChainDepth α} :=
      ⟨hτ, by unfold totalChainDepth; omega⟩
    obtain ⟨σ, ⟨hσ, -⟩, hστ⟩ := (Set.ext_iff.1 heq τ).2 hmem
    exact ⟨σ, hσ, hστ⟩

/-- Theorem 3.15.16, (3.71): for a natural labeling, `P` satisfies the `δ`-chain condition if and
only if `x^{C(p,2) - δ(P)} W_P(1/x) = W_P(x)`. -/
@[enumerative_combinatorics "thm_3_15_16"]
theorem deltaChainCondition_iff_reflect [DecidableLE α] {ω : α ≃ Fin p}
    (hω : StrictMono ω) :
    DeltaChainCondition α ↔
      reflect (p.choose 2 - totalChainDepth α) (pOmegaMajPoly ω) = pOmegaMajPoly ω := by
  obtain ⟨hδ, -, -⟩ := coeff_pOmegaMajPoly_choose_sub hω
  have hω' := strictAnti_complLabeling hω
  have hdeg : (pOmegaMajPoly ω).natDegree ≤ p.choose 2 - totalChainDepth α :=
    (natDegree_pOmegaMajPoly hω).le
  -- `x^{C(p,2)} W_P(1/x) = x^{δ(P)} · x^{C(p,2) - δ(P)} W_P(1/x)`
  have hsplit : reflect (p.choose 2) (pOmegaMajPoly ω) =
      reflect (p.choose 2 - totalChainDepth α) (pOmegaMajPoly ω) * X ^ totalChainDepth α := by
    have := reflect_mul (pOmegaMajPoly ω) 1 hdeg
      (natDegree_one.trans_le (Nat.zero_le (totalChainDepth α)))
    rwa [mul_one, Nat.sub_add_cancel hδ,
      show reflect (totalChainDepth α) (1 : ℤ[X]) = X ^ totalChainDepth α by simp] at this
  have step1 : reflect (p.choose 2 - totalChainDepth α) (pOmegaMajPoly ω) = pOmegaMajPoly ω ↔
      pOmegaMajPoly ω * X ^ totalChainDepth α = pOmegaMajPoly (complLabeling ω) := by
    rw [pOmegaMajPoly_complLabeling, hsplit]
    exact ⟨fun h => by rw [h], fun h => (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) h).symm⟩
  have hQ : (∏ i ∈ range p, (1 - PowerSeries.X ^ (i + 1)) : PowerSeries ℤ) ≠ 0 := fun h => by
    have := constantCoeff_prod_one_sub_X_pow_natLabelings (p := p)
    rw [h, map_zero] at this
    exact zero_ne_one this
  have step2 : pOmegaMajPoly ω * X ^ totalChainDepth α = pOmegaMajPoly (complLabeling ω) ↔
      pOmegaSeries ω * PowerSeries.X ^ totalChainDepth α = pOmegaSeries (complLabeling ω) := by
    rw [← Polynomial.coe_inj, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      ← pOmegaSeries_mul_prod ω, ← pOmegaSeries_mul_prod (complLabeling ω), mul_right_comm]
    exact mul_left_inj' hQ
  have step3 : pOmegaSeries ω * PowerSeries.X ^ totalChainDepth α =
        pOmegaSeries (complLabeling ω) ↔
      ∀ m, pOmegaCount ω m = pOmegaCount (complLabeling ω) (m + totalChainDepth α) := by
    rw [mul_comm]
    constructor
    · intro h m
      have := congrArg (PowerSeries.coeff (m + totalChainDepth α)) h
      rw [PowerSeries.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel,
        pOmegaSeries, pOmegaSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
      exact_mod_cast this
    · intro h
      ext n
      rw [PowerSeries.coeff_X_pow_mul', pOmegaSeries, pOmegaSeries, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
      split_ifs with hn
      · rw [h, Nat.sub_add_cancel hn]
      · rw [pOmegaCount_eq_zero_of_strictAnti hω' (not_le.1 hn), Nat.cast_zero]
  rw [step1, step2, step3, ← bijOn_add_chainDepth_iff, bijOn_add_chainDepth_iff_ncard_eq]
  simp only [pOmegaCount, isPOmegaPartition_iff_antitone_of_strictMono hω,
    isPOmegaPartition_iff_strictAnti_of_strictAnti hω']

variable [DecidableEq α] [DecidableLE α]

omit [DecidableEq α] [DecidableLE α] in
/-- Every finite poset has a natural labeling (a linear extension). -/
private theorem exists_strictMono_equiv_fin_card_of_natLab :
    ∃ ω : α ≃ Fin (Fintype.card α), StrictMono ω := by
  classical
  let _ : Fintype (LinearExtension α) := ‹Fintype α›
  let e : Fin (Fintype.card α) ≃o LinearExtension α :=
    Fintype.orderIsoFinOfCardEq (LinearExtension α) rfl
  refine ⟨(Equiv.refl α).trans e.symm.toEquiv, fun x y hxy => ?_⟩
  exact e.symm.strictMono (lt_of_le_of_ne (toLinearExtension.monotone hxy.le) hxy.ne)

omit [Fintype α] [DecidableEq α] [DecidableLE α] in
/-- A nonempty finite poset has a chain `t_0 < ⋯ < t_ℓ` of length `ℓ = ℓ(P)`. -/
private theorem exists_ltSeries_length_eq_posetLength_of_natLab [Finite α] [Nonempty α] :
    ∃ s : LTSeries α, s.length = posetLength α := by
  have := Fintype.ofFinite α
  have : FiniteDimensionalOrder α := by
    rcases finiteDimensionalOrder_or_infiniteDimensionalOrder α with h | h
    · exact h
    · exfalso
      obtain ⟨x, hx⟩ := h.exists_relSeries_with_length (Fintype.card α)
      have := Fintype.card_le_of_injective _ (LTSeries.strictMono x).injective
      simp only [Fintype.card_fin] at this
      omega
  refine ⟨LTSeries.longestOf α, ?_⟩
  rw [posetLength, Order.krullDim_eq_length_of_finiteDimensionalOrder]
  rfl

/-- `Ω_P(m) = #A_m(P)` for `m ∈ ℕ`. -/
private theorem orderPolynomial_eval_natCast_eq_card_orderRevMaps (m : ℕ) :
    (orderPolynomial α).eval (m : ℚ) = #(orderRevMaps α m) := by
  obtain ⟨ω, hω⟩ := exists_strictMono_equiv_fin_card_of_natLab (α := α)
  rw [orderPolynomial_eq_pOmegaOrderPoly hω, pOmegaOrderPoly_eval]
  congr 1
  unfold pOmegaOrderCount orderRevMaps
  congr 1
  ext σ
  simp [isPOmegaPartition_iff_antitone_of_strictMono hω]

/-- `Ω_P(-m) = (-1)^p #Ā_m(P)` for `m ∈ ℕ`. -/
private theorem orderPolynomial_eval_neg_natCast_eq_card_strictOrderRevMaps (m : ℕ) :
    (orderPolynomial α).eval (-(m : ℚ)) =
      (-1) ^ Fintype.card α * #(strictOrderRevMaps α m) := by
  obtain ⟨ω, hω⟩ := exists_strictMono_equiv_fin_card_of_natLab (α := α)
  have h := congrArg (eval (m : ℚ)) (pOmegaOrderPoly_complLabeling ω)
  have hc : pOmegaOrderCount (complLabeling ω) m = #(strictOrderRevMaps α m) := by
    unfold pOmegaOrderCount strictOrderRevMaps
    congr 1
    ext σ
    simp [isPOmegaPartition_iff_strictAnti_of_strictAnti (strictAnti_complLabeling hω)]
  rw [pOmegaOrderPoly_eval, hc, eval_mul, eval_comp, eval_neg, eval_X, eval_pow, eval_neg,
    eval_one] at h
  rw [orderPolynomial_eq_pOmegaOrderPoly hω, h, ← mul_assoc, ← mul_pow]
  norm_num

omit [DecidableLE α] in
/-- `#A_1(P) = 1`: the only order-reversing map `P → [1]` is the constant map. -/
private theorem card_orderRevMaps_one_of_natLab : #(orderRevMaps α 1) = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun _ => 1, ?_⟩
  ext σ
  simp only [orderRevMaps, mem_filter, Fintype.mem_piFinset, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    funext t
    have := h t
    omega
  · rintro rfl
    exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, antitone_const⟩

omit [DecidableLE α] in
/-- `θ_i` is a bijection iff `#A_i(P) = #Ā_{ℓ+i}(P)`. -/
private theorem bijOn_orderRevMaps_iff_card_eq_of_natLab (i : ℕ) :
    Set.BijOn (fun σ : α → ℕ => σ + chainDepth) ↑(orderRevMaps α i)
        ↑(strictOrderRevMaps α (posetLength α + i)) ↔
      #(orderRevMaps α i) = #(strictOrderRevMaps α (posetLength α + i)) := by
  -- between finite sets, an injection `s → t` is a bijection iff `#s = #t`
  obtain ⟨h1, h2⟩ := mapsTo_orderRevMaps_add_chainDepth (α := α) i
  refine ⟨fun h => Finset.card_nbij _ h1 h2 h.surjOn, fun h => ⟨h1, h2, fun b hb => ?_⟩⟩
  obtain ⟨a, ha, rfl⟩ := Finset.surj_on_of_inj_on_of_card_le (fun a _ => a + chainDepth)
    (fun a ha => h1 ha) (fun a₁ a₂ ha₁ ha₂ he => h2 ha₁ ha₂ he) h.ge b hb
  exact ⟨a, ha, rfl⟩

/-- Corollary 3.15.18, first claim: `Ω_P(-1) = Ω_P(-2) = ⋯ = Ω_P(-ℓ) = 0`. -/
@[enumerative_combinatorics "cor_3_15_18"]
theorem orderPolynomial_eval_neg_eq_zero {m : ℕ} (hm : m ∈ Icc 1 (posetLength α)) :
    (orderPolynomial α).eval (-(m : ℚ)) = 0 := by
  rw [orderPolynomial_eval_neg_natCast_eq_card_strictOrderRevMaps]
  suffices strictOrderRevMaps α m = ∅ by simp [this]
  rw [mem_Icc] at hm
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [posetLength, Order.krullDim_eq_bot] at hm
    omega
  obtain ⟨s, hs⟩ := exists_ltSeries_length_eq_posetLength_of_natLab (α := α)
  ext σ
  simp only [strictOrderRevMaps, mem_filter, Fintype.mem_piFinset, mem_Icc,
    Finset.notMem_empty, iff_false, not_and]
  intro hσ hanti
  have key : ∀ k (hk : k < s.length + 1), σ (s ⟨k, hk⟩) + k ≤ σ (s 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : σ (s ⟨k + 1, hk⟩) < σ (s ⟨k, by omega⟩) :=
        hanti (s.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self k)))
      omega
  have := key s.length (by omega)
  have h3 := hσ (s ⟨s.length, by omega⟩)
  have h4 := hσ (s 0)
  omega

/-- Corollary 3.15.18(a): `P` satisfies the `λ`-chain condition if and only if
`Ω_P(-ℓ-1) = (-1)^p`. -/
@[enumerative_combinatorics "cor_3_15_18a"]
theorem lambdaChainCondition_iff_orderPolynomial_eval :
    LambdaChainCondition α ↔
      (orderPolynomial α).eval (-(posetLength α : ℚ) - 1) = (-1) ^ Fintype.card α := by
  have hcast : -(posetLength α : ℚ) - 1 = -((posetLength α + 1 : ℕ) : ℚ) := by
    push_cast
    ring
  rw [hcast, orderPolynomial_eval_neg_natCast_eq_card_strictOrderRevMaps,
    ← bijOn_orderRevMaps_one_iff, bijOn_orderRevMaps_iff_card_eq_of_natLab,
    card_orderRevMaps_one_of_natLab]
  have hs : ((-1 : ℚ) ^ Fintype.card α) ≠ 0 := by simp
  constructor
  · intro h
    rw [← h]
    simp
  · intro h
    have : (#(strictOrderRevMaps α (posetLength α + 1)) : ℚ) = 1 :=
      mul_left_cancel₀ hs (h.trans (mul_one _).symm)
    exact_mod_cast this.symm

/-- Corollary 3.15.18(b): for nonempty `P`, the following are equivalent: (i) `P` is graded;
(ii) `Ω_P(-ℓ-1) = (-1)^p` and `Ω_P(-ℓ-2) = (-1)^p Ω_P(2)`; (iii) `Ω_P(-ℓ-m) = (-1)^p Ω_P(m)` for
all `m ∈ ℤ`. (For the empty poset (ii) and (iii) hold but it is not graded in the sense of
`IsGradedOfRank`.) -/
@[enumerative_combinatorics "cor_3_15_18b"]
theorem tfae_isGradedOfRank_orderPolynomial [Nonempty α] :
    List.TFAE
      [∃ n, IsGradedOfRank α n,
        (orderPolynomial α).eval (-(posetLength α : ℚ) - 1) = (-1) ^ Fintype.card α ∧
          (orderPolynomial α).eval (-(posetLength α : ℚ) - 2) =
            (-1) ^ Fintype.card α * (orderPolynomial α).eval 2,
        ∀ m : ℤ, (orderPolynomial α).eval (-(posetLength α : ℚ) - m) =
          (-1) ^ Fintype.card α * (orderPolynomial α).eval (m : ℚ)] := by
  have hs : ((-1 : ℚ) ^ Fintype.card α) ≠ 0 := by simp
  tfae_have 1 → 3 := by
    rintro ⟨n, hn⟩ m
    have key : ∀ i : ℕ, 1 ≤ i → (orderPolynomial α).eval (-(posetLength α : ℚ) - i) =
        (-1) ^ Fintype.card α * (orderPolynomial α).eval (i : ℚ) := by
      intro i hi
      have hcast : -(posetLength α : ℚ) - i = -((posetLength α + i : ℕ) : ℚ) := by
        push_cast
        ring
      rw [hcast, orderPolynomial_eval_neg_natCast_eq_card_strictOrderRevMaps,
        orderPolynomial_eval_natCast_eq_card_orderRevMaps,
        (bijOn_orderRevMaps_iff_card_eq_of_natLab i).1
          (bijOn_orderRevMaps_of_isGradedOfRank hn hi)]
    have hpoly : (orderPolynomial α).comp (-C (posetLength α : ℚ) - X) =
        C ((-1) ^ Fintype.card α) * orderPolynomial α := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine Set.Infinite.mono ?_
        (Set.infinite_range_of_injective (f := fun i : ℕ => ((i + 1 : ℕ) : ℚ)) ?_)
      · rintro _ ⟨i, rfl⟩
        simp only [Set.mem_ofPred_eq, eval_comp, eval_sub, eval_neg, eval_C, eval_X, eval_mul]
        exact key _ (by omega)
      · intro a b h
        simpa using h
    simpa [eval_comp] using congrArg (eval (m : ℚ)) hpoly
  tfae_have 3 → 2 := by
    intro h
    have h1 := h 1
    have h2 := h 2
    have hΩ1 : (orderPolynomial α).eval 1 = 1 := by
      have := orderPolynomial_eval_natCast_eq_card_orderRevMaps (α := α) 1
      rw [card_orderRevMaps_one_of_natLab] at this
      simpa using this
    push_cast at h1 h2
    exact ⟨by rw [h1, hΩ1, mul_one], h2⟩
  tfae_have 2 → 1 := by
    rintro ⟨h1, h2⟩
    rw [← bijOn_orderRevMaps_one_two_iff]
    refine ⟨bijOn_orderRevMaps_one_iff.2 (lambdaChainCondition_iff_orderPolynomial_eval.2 h1),
      ?_⟩
    rw [bijOn_orderRevMaps_iff_card_eq_of_natLab]
    have hcast : -(posetLength α : ℚ) - 2 = -((posetLength α + 2 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [hcast, orderPolynomial_eval_neg_natCast_eq_card_strictOrderRevMaps,
      show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      orderPolynomial_eval_natCast_eq_card_orderRevMaps] at h2
    exact_mod_cast (mul_left_cancel₀ hs h2).symm
  tfae_finish

end EnumerativeCombinatorics
