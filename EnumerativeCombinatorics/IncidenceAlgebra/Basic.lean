/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Section 3.6: Incidence algebras

Results of Section 3.6 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 299-302). The
incidence algebra `I(P,K)`, its identity `δ` and the zeta function `ζ` are Mathlib's
`IncidenceAlgebra 𝕜 α`, `1` and `IncidenceAlgebra.zeta 𝕜`. Here: the invertibility criterion
(Proposition 3.6.2) and the recursion (3.13) for the inverse, the fact that `f⁻¹(s,u)` depends
only on `[s,u]`, the powers of `ζ` and of `ζ - 1` as (multi)chain counts, and the inverse of
`2 - ζ` as the total number of chains.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset IncidenceAlgebra

variable {𝕜 α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-! ### Invertibility (Proposition 3.6.2, p. 299-300) -/

omit [DecidableEq α] in
/-- The value `(f * g)(s, u)` for `s ≤ u`, with the term `t = s` split off. -/
theorem mul_apply_eq_add_sum_Ioc [Ring 𝕜] (f g : IncidenceAlgebra 𝕜 α) {s u : α}
    (h : s ≤ u) : (f * g) s u = f s s * g s u + ∑ t ∈ Ioc s u, f s t * g t u := by
  rw [mul_apply, Icc_eq_cons_Ioc h, sum_cons]

/-- The recursion (3.12)-(3.13) for the inverse: over any ring, if every `f(t,t)` is a unit, then
`f g = δ` if and only if `g(s,s) = f(s,s)⁻¹` for all `s` and
`g(s,u) = -f(s,s)⁻¹ ∑_{s < t ≤ u} f(s,t) g(t,u)` for all `s < u`. -/
@[enumerative_combinatorics "lem_3_6_p300_inv_rec"]
theorem mul_eq_one_iff_inverse_rec [Ring 𝕜] (f g : IncidenceAlgebra 𝕜 α)
    (hf : ∀ t, IsUnit (f t t)) :
    f * g = 1 ↔ (∀ s, g s s = Ring.inverse (f s s)) ∧
      ∀ s u, s < u → g s u = -Ring.inverse (f s s) * ∑ t ∈ Ioc s u, f s t * g t u := by
  constructor
  · intro hfg
    refine ⟨fun s => ?_, fun s u hsu => ?_⟩
    · have h1 := congrArg (fun k : IncidenceAlgebra 𝕜 α => k s s) hfg
      simp only [mul_apply_eq_add_sum_Ioc f g le_rfl, Ioc_self, sum_empty, add_zero,
        one_apply, ↓reduceIte] at h1
      rw [← Ring.inverse_mul_cancel_left (f s s) (g s s) (hf s), h1, mul_one]
    · have h1 := congrArg (fun k : IncidenceAlgebra 𝕜 α => k s u) hfg
      simp only [mul_apply_eq_add_sum_Ioc f g hsu.le, one_apply, if_neg hsu.ne] at h1
      rw [← Ring.inverse_mul_cancel_left (f s s) (g s u) (hf s), eq_neg_of_add_eq_zero_left h1,
        neg_mul, mul_neg]
  · rintro ⟨hd, hr⟩
    ext s u hsu
    rw [mul_apply_eq_add_sum_Ioc f g hsu, one_apply]
    rcases hsu.eq_or_lt with rfl | hlt
    · rw [Ioc_self, sum_empty, add_zero, hd, Ring.mul_inverse_cancel _ (hf s), if_pos rfl]
    · rw [hr s u hlt, if_neg hlt.ne, neg_mul, mul_neg,
        Ring.mul_inverse_cancel_left _ _ (hf s), neg_add_cancel]

/-- The function underlying the right inverse of `f`, defined by the recursion (3.13). -/
noncomputable def rightInvFun [Ring 𝕜] (f : IncidenceAlgebra 𝕜 α) (s u : α) : 𝕜 :=
  if s = u then Ring.inverse (f s s) else
    -Ring.inverse (f s s) * ∑ t ∈ (Ioc s u).attach,
      have ht := mem_Ioc.1 t.2
      have : #(Icc (t : α) u) < #(Icc s u) :=
        card_lt_card (Icc_ssubset_Icc_left (ht.1.le.trans ht.2) ht.1 le_rfl)
      f s t * rightInvFun f t u
termination_by #(Icc s u)

/-- The defining recursion of `rightInvFun`. -/
theorem rightInvFun_eq [Ring 𝕜] (f : IncidenceAlgebra 𝕜 α) (s u : α) :
    rightInvFun f s u = if s = u then Ring.inverse (f s s) else
      -Ring.inverse (f s s) * ∑ t ∈ Ioc s u, f s t * rightInvFun f t u := by
  rw [rightInvFun]
  congr 2
  exact sum_attach (Ioc s u) (fun t => f s t * rightInvFun f t u)

/-- The right inverse of `f ∈ I(P)` given by the recursion (3.13); it is a right inverse when
every `f(t,t)` is a unit (`mul_rightInv`). -/
noncomputable def rightInv [Ring 𝕜] (f : IncidenceAlgebra 𝕜 α) : IncidenceAlgebra 𝕜 α where
  toFun := rightInvFun f
  eq_zero_of_not_le' s u h := by
    rw [rightInvFun_eq, if_neg (fun h' => h h'.le),
      Ioc_eq_empty (fun h' => h h'.le), sum_empty, mul_zero]

/-- The value of `rightInv f` at `(s, u)` is `rightInvFun f s u`. -/
theorem rightInv_apply [Ring 𝕜] (f : IncidenceAlgebra 𝕜 α) (s u : α) :
    rightInv f s u = rightInvFun f s u := rfl

/-- If every `f(t,t)` is a unit, then `rightInv f` is a right inverse of `f`. -/
theorem mul_rightInv [Ring 𝕜] (f : IncidenceAlgebra 𝕜 α) (hf : ∀ t, IsUnit (f t t)) :
    f * rightInv f = 1 := by
  refine (mul_eq_one_iff_inverse_rec f _ hf).2 ⟨fun s => ?_, fun s u hsu => ?_⟩
  · rw [rightInv_apply, rightInvFun_eq, if_pos rfl]
  · simp only [rightInv_apply]
    rw [rightInvFun_eq, if_neg hsu.ne]

/-- Proposition 3.6.2 over an arbitrary (not necessarily commutative) ring `R`:
`f ∈ I(P,R)` is a unit if and only if every diagonal value `f(t,t)` is a unit of `R`. -/
@[enumerative_combinatorics "lem_3_6_p300_isunit_iff"]
theorem isUnit_incidenceAlgebra_iff [Ring 𝕜] (f : IncidenceAlgebra 𝕜 α) :
    IsUnit f ↔ ∀ t, IsUnit (f t t) := by
  constructor
  · rintro ⟨v, rfl⟩ t
    have h1 := congrArg (fun k : IncidenceAlgebra 𝕜 α => k t t) v.mul_inv
    have h2 := congrArg (fun k : IncidenceAlgebra 𝕜 α => k t t) v.inv_mul
    simp only [mul_apply, Icc_self, sum_singleton, one_apply, ↓reduceIte] at h1 h2
    exact ⟨⟨_, _, h1, h2⟩, rfl⟩
  · intro hf
    set g := rightInv f
    have hfg : f * g = 1 := mul_rightInv f hf
    have hg : ∀ t, IsUnit (g t t) := fun t => by
      rw [((mul_eq_one_iff_inverse_rec f g hf).1 hfg).1 t]
      exact (hf t).ringInverse
    have hgh : g * rightInv g = 1 := mul_rightInv g hg
    exact ⟨⟨f, g, hfg, by rwa [left_inv_eq_right_inv hfg hgh]⟩, rfl⟩

/-- Proposition 3.6.2 (a)-(d), over a division ring (the book takes a field): for `f ∈ I(P,K)`
the following are equivalent: `f` has a left inverse; `f` has a right inverse; `f` has a two-sided
inverse; `f(t,t) ≠ 0` for all `t ∈ P`. -/
@[enumerative_combinatorics "prop_3_6_2a"]
theorem tfae_exists_inverse_incidenceAlgebra [DivisionRing 𝕜] (f : IncidenceAlgebra 𝕜 α) :
    List.TFAE [∃ g, g * f = 1, ∃ g, f * g = 1, ∃ g, g * f = 1 ∧ f * g = 1,
      ∀ t, f t t ≠ 0] := by
  have diag : ∀ g h : IncidenceAlgebra 𝕜 α, g * h = 1 → ∀ t, g t t * h t t = 1 := by
    intro g h hgh t
    simpa only [mul_apply, Icc_self, sum_singleton, one_apply, ↓reduceIte] using
      congrArg (fun k : IncidenceAlgebra 𝕜 α => k t t) hgh
  tfae_have 1 → 4 := by
    rintro ⟨g, hg⟩ t ht
    simpa [ht] using diag g f hg t
  tfae_have 2 → 4 := by
    rintro ⟨g, hg⟩ t ht
    simpa [ht] using diag f g hg t
  tfae_have 4 → 3 := by
    intro hf
    obtain ⟨v, rfl⟩ := (isUnit_incidenceAlgebra_iff f).2 fun t => (hf t).isUnit
    exact ⟨↑v⁻¹, v.inv_mul, v.mul_inv⟩
  tfae_have 3 → 1 := fun ⟨g, hg, _⟩ => ⟨g, hg⟩
  tfae_have 3 → 2 := fun ⟨g, _, hg⟩ => ⟨g, hg⟩
  tfae_finish

omit [LocallyFiniteOrder α] [DecidableEq α] in
/-- An order isomorphism `[s,u] ≃o [s',u']` sends `s` to `s'`. -/
theorem coe_orderIso_Icc_apply_left {β : Type*} [PartialOrder β] {s u : α} {s' u' : β}
    (e : Set.Icc s u ≃o Set.Icc s' u') (hsu : s ≤ u) :
    ((e ⟨s, le_rfl, hsu⟩ : Set.Icc s' u') : β) = s' := by
  refine le_antisymm ?_ (e ⟨s, le_rfl, hsu⟩).2.1
  have h : e ⟨s, le_rfl, hsu⟩ ≤ e (e.symm ⟨s', le_rfl,
      (e ⟨s, le_rfl, hsu⟩).2.1.trans (e ⟨s, le_rfl, hsu⟩).2.2⟩) :=
    e.le_iff_le.2 (e.symm _).2.1
  rwa [e.apply_symm_apply] at h

omit [LocallyFiniteOrder α] [DecidableEq α] in
/-- An order isomorphism `[s,u] ≃o [s',u']` sends `u` to `u'`. -/
theorem coe_orderIso_Icc_apply_right {β : Type*} [PartialOrder β] {s u : α} {s' u' : β}
    (e : Set.Icc s u ≃o Set.Icc s' u') (hsu : s ≤ u) :
    ((e ⟨u, hsu, le_rfl⟩ : Set.Icc s' u') : β) = u' := by
  refine le_antisymm (e ⟨u, hsu, le_rfl⟩).2.2 ?_
  have h : e (e.symm ⟨u', (e ⟨u, hsu, le_rfl⟩).2.1.trans (e ⟨u, hsu, le_rfl⟩).2.2,
      le_rfl⟩) ≤ e ⟨u, hsu, le_rfl⟩ :=
    e.le_iff_le.2 (e.symm _).2.2
  rwa [e.apply_symm_apply] at h

/-- If `F` has two-sided inverse `g`, `F'` has left inverse `g'`, and `F(x,y) = F'(e x, e y)` on
`[s,u]` for an order isomorphism `e : [s,u] ≃o [s',u']`, then `g(x,y) = g'(e x, e y)` on
`[s,u]`. -/
theorem apply_eq_apply_of_orderIso_of_mul_eq_one [Ring 𝕜] {β : Type*} [PartialOrder β]
    [LocallyFiniteOrder β] [DecidableEq β] {F g : IncidenceAlgebra 𝕜 α}
    {F' g' : IncidenceAlgebra 𝕜 β} {s u : α} {s' u' : β} (e : Set.Icc s u ≃o Set.Icc s' u')
    (hgF : g * F = 1) (hFg : F * g = 1) (hgF' : g' * F' = 1)
    (hf : ∀ x y : Set.Icc s u, F x y = F' (e x) (e y)) (x y : Set.Icc s u) :
    g x y = g' (e x) (e y) := by
  induction y using WellFoundedLT.induction with
  | _ y ih =>
  by_cases hxy : x ≤ y
  swap
  · have h1 : ¬ (x : α) ≤ y := hxy
    have h2 : ¬ ((e x : Set.Icc s' u') : β) ≤ e y := fun h => hxy (e.le_iff_le.1 h)
    rw [apply_eq_zero_of_not_le h1, apply_eq_zero_of_not_le h2]
  have hxy' : (x : α) ≤ y := hxy
  have hexy : ((e x : Set.Icc s' u') : β) ≤ e y := e.le_iff_le.2 hxy
  have h1 := congrArg (fun k => k x y) hgF
  have h2 := congrArg (fun k => k (e x) (e y)) hgF'
  simp only [mul_apply] at h1 h2
  rw [← Ico_insert_right hxy', sum_insert right_notMem_Ico] at h1
  rw [← Ico_insert_right hexy, sum_insert right_notMem_Ico] at h2
  have hone : (1 : IncidenceAlgebra 𝕜 α) x y = (1 : IncidenceAlgebra 𝕜 β) (e x) (e y) := by
    simp only [one_apply]
    congr 1
    simp only [← Subtype.ext_iff, e.apply_eq_iff_eq]
  have hmem : ∀ t ∈ Ico (x : α) y, t ∈ Set.Icc s u := fun t ht => by
    rw [mem_Ico] at ht
    exact ⟨x.2.1.trans ht.1, ht.2.le.trans y.2.2⟩
  have hmem' : ∀ t ∈ Ico ((e x : Set.Icc s' u') : β) (e y), t ∈ Set.Icc s' u' := fun t ht => by
    rw [mem_Ico] at ht
    exact ⟨(e x).2.1.trans ht.1, ht.2.le.trans (e y).2.2⟩
  have h3 : ∑ t ∈ Ico (x : α) y, g x t * F t y =
      ∑ t ∈ Ico ((e x : Set.Icc s' u') : β) (e y), g' (e x) t * F' t (e y) := by
    refine sum_bij' (fun t ht => (e ⟨t, hmem t ht⟩ : β))
      (fun t ht => ((e.symm ⟨t, hmem' t ht⟩ : Set.Icc s u) : α)) ?_ ?_
      (fun _ _ => by simp) (fun _ _ => by simp) ?_
    · intro t ht
      have := mem_Ico.1 ht
      rw [mem_Ico]
      exact ⟨e.le_iff_le.2 (show x ≤ ⟨t, hmem t ht⟩ from this.1),
        e.lt_iff_lt.2 (show (⟨t, hmem t ht⟩ : Set.Icc s u) < y from this.2)⟩
    · intro t ht
      have := mem_Ico.1 ht
      rw [mem_Ico]
      exact ⟨e.le_symm_apply.2 (show e x ≤ ⟨t, hmem' t ht⟩ from this.1),
        e.symm_apply_lt.2 (show (⟨t, hmem' t ht⟩ : Set.Icc s' u') < e y from this.2)⟩
    · intro t ht
      rw [ih ⟨t, hmem t ht⟩ (show (⟨t, hmem t ht⟩ : Set.Icc s u) < y from (mem_Ico.1 ht).2)]
      congr 1
      exact hf ⟨t, hmem t ht⟩ y
  have hyy := congrArg (fun k => k y y) hFg
  simp only [mul_apply, Icc_self, sum_singleton, one_apply, if_true] at hyy
  rw [h3, hone, ← h2, ← hf y y] at h1
  simpa only [mul_assoc, hyy, mul_one] using congrArg (· * g y y) (add_right_cancel h1)

/-- Proposition 3.6.2, "Moreover": `f⁻¹(s,u)` depends only on the poset `[s,u]` (and on the
restriction of `f` to its intervals). If `e : [s,u] ≅ [s',u']` is an order isomorphism, `f` and
`f'` are invertible elements of `I(P)` and `I(P')` with `f(x,y) = f'(e x, e y)` for all
`x, y ∈ [s,u]`, then `f⁻¹(s,u) = f'⁻¹(s',u')`. Stated over any ring. -/
@[enumerative_combinatorics "prop_3_6_2b"]
theorem units_inv_apply_eq_of_orderIso [Ring 𝕜] {β : Type*} [PartialOrder β]
    [LocallyFiniteOrder β] [DecidableEq β] (f : (IncidenceAlgebra 𝕜 α)ˣ)
    (f' : (IncidenceAlgebra 𝕜 β)ˣ) {s u : α} {s' u' : β} (e : Set.Icc s u ≃o Set.Icc s' u')
    (hf : ∀ x y : Set.Icc s u,
      (f : IncidenceAlgebra 𝕜 α) x y = (f' : IncidenceAlgebra 𝕜 β) (e x) (e y)) :
    (↑f⁻¹ : IncidenceAlgebra 𝕜 α) s u = (↑f'⁻¹ : IncidenceAlgebra 𝕜 β) s' u' := by
  by_cases hsu : s ≤ u
  · have := apply_eq_apply_of_orderIso_of_mul_eq_one e f.inv_mul f.mul_inv f'.inv_mul hf
      ⟨s, le_rfl, hsu⟩ ⟨u, hsu, le_rfl⟩
    rwa [coe_orderIso_Icc_apply_left e hsu, coe_orderIso_Icc_apply_right e hsu] at this
  · have hsu' : ¬ s' ≤ u' := fun h => by
      obtain ⟨x, hx⟩ := e.symm ⟨s', le_rfl, h⟩
      exact hsu (hx.1.trans hx.2)
    rw [apply_eq_zero_of_not_le hsu, apply_eq_zero_of_not_le hsu']

/-! ### Powers of `ζ` and of `ζ - 1` (pp. 300-301) -/

omit [LocallyFiniteOrder α] [DecidableEq α] in
/-- Sequences `s = f 0, …, f k = u` whose consecutive entries are related by `r`. -/
private abbrev RelChain (r : α → α → Prop) (k : ℕ) (s u : α) : Type _ :=
  {f : Fin (k + 1) → α // (∀ i : Fin k, r (f i.castSucc) (f i.succ)) ∧ f 0 = s ∧
    f (Fin.last k) = u}

omit [LocallyFiniteOrder α] [DecidableEq α] in
private lemma RelChain.monotone {r : α → α → Prop} (hr : ∀ x y, r x y → x ≤ y) {k : ℕ}
    {s u : α} (f : RelChain r k s u) : Monotone f.1 :=
  Fin.monotone_iff_le_succ.2 fun i => hr _ _ (f.2.1 i)

omit [DecidableEq α] in
private lemma RelChain.mem_Icc {r : α → α → Prop} (hr : ∀ x y, r x y → x ≤ y) {k : ℕ}
    {s u : α} (f : RelChain r k s u) (i : Fin (k + 1)) : f.1 i ∈ Icc s u := by
  have hm := RelChain.monotone hr f
  obtain ⟨f, hf, rfl, rfl⟩ := f
  exact Finset.mem_Icc.2 ⟨hm (Fin.zero_le i), hm (Fin.le_last i)⟩

/-- Splitting off the last step of a chain: a chain of length `k + 1` from `s` to `u` is a
chain of length `k` from `s` to some `t ∈ [s,u]` with `r t u`. -/
private def RelChain.equivSigma (r : α → α → Prop) (k : ℕ) (s u : α)
    (hr : ∀ x y, r x y → x ≤ y) :
    RelChain r (k + 1) s u ≃ Σ t : {t // t ∈ Icc s u ∧ r t u}, RelChain r k s t where
  toFun f := ⟨⟨f.1 (Fin.last k).castSucc, RelChain.mem_Icc hr f _, by
      have := f.2.1 (Fin.last k)
      rwa [Fin.succ_last, f.2.2.2] at this⟩,
    ⟨Fin.init f.1, fun i => f.2.1 i.castSucc, f.2.2.1, rfl⟩⟩
  invFun p := ⟨Fin.snoc p.2.1 u, by
      refine ⟨fun i => ?_, ?_, by simp⟩
      · induction i using Fin.lastCases with
        | last =>
          rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, p.2.2.2.2]
          exact p.1.2.2
        | cast j =>
          rw [show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc,
            Fin.snoc_castSucc]
          exact p.2.2.1 j
      · exact (Fin.snoc_castSucc (α := fun _ => α) _ _ 0).trans p.2.2.2.1⟩
  left_inv f := by
    obtain ⟨f, hf1, hf2, rfl⟩ := f
    exact Subtype.ext (Fin.snoc_init_self f)
  right_inv p := by
    obtain ⟨⟨t, ht⟩, g, hg⟩ := p
    refine Sigma.subtype_ext ?_ ?_
    · apply Subtype.ext
      simp only [Fin.snoc_castSucc]
      exact hg.2.2
    · simp

omit [PartialOrder α] [LocallyFiniteOrder α] in
private lemma natCard_relChain_zero (r : α → α → Prop) (s u : α) :
    Nat.card (RelChain r 0 s u) = if s = u then 1 else 0 := by
  split_ifs with h
  · subst h
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨fun _ => s, fun i => i.elim0, rfl, rfl⟩, fun f => ?_⟩
    apply Subtype.ext
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact f.2.2.1
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun f => h (f.2.2.1.symm.trans f.2.2.2)⟩)

omit [DecidableEq α] in
private lemma natCard_relChain_succ {r : α → α → Prop} [DecidableRel r]
    (hr : ∀ x y, r x y → x ≤ y) (k : ℕ) (s u : α) : Nat.card (RelChain r (k + 1) s u) =
      ∑ t ∈ Icc s u, if r t u then Nat.card (RelChain r k s t) else 0 := by
  have : ∀ t, Finite (RelChain r k s t) := fun t =>
    Finite.of_injective (β := Fin (k + 1) → Icc s t)
      (fun f i => ⟨f.1 i, RelChain.mem_Icc hr f i⟩) fun _ _ h =>
        Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  let : Fintype {t // t ∈ Icc s u ∧ r t u} :=
    Fintype.subtype ((Icc s u).filter (r · u)) (by simp)
  rw [Nat.card_congr (RelChain.equivSigma r k s u hr), Nat.card_sigma, ← sum_filter,
    Finset.sum_subtype ((Icc s u).filter (r · u)) (p := fun t => t ∈ Icc s u ∧ r t u)
      (by simp)]

/-- If `g(x,y) = [r x y]` for a relation `r` contained in `≤`, then `g^k(s,u)` counts the
sequences `s = s₀ r s₁ r ⋯ r s_k = u`. -/
private lemma pow_apply_eq_natCard_relChain [Semiring 𝕜] {r : α → α → Prop} [DecidableRel r]
    (hr : ∀ x y, r x y → x ≤ y) (g : IncidenceAlgebra 𝕜 α)
    (hg : ∀ x y, g x y = if r x y then 1 else 0) (k : ℕ) (s u : α) :
    (g ^ k) s u = Nat.card (RelChain r k s u) := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero, one_apply, natCard_relChain_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, mul_apply, natCard_relChain_succ hr, Nat.cast_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [ih, hg]
    split_ifs <;> simp

variable [DecidableLE α]

/-- For `k ∈ ℕ` (`k = 0` included, `ζ⁰ = δ`), `ζ^k(s,u)` is the number of multichains
`s = s₀ ≤ s₁ ≤ ⋯ ≤ s_k = u` of length `k` from `s` to `u`. -/
@[enumerative_combinatorics "lem_3_6_p300_zeta_pow"]
theorem zeta_pow_apply [Semiring 𝕜] (k : ℕ) (s u : α) :
    (zeta 𝕜 ^ k : IncidenceAlgebra 𝕜 α) s u = multichainCount s u k := by
  classical
  rw [pow_apply_eq_natCard_relChain (r := (· ≤ ·)) (fun _ _ h => h) _
    (fun x y => by rw [zeta_apply])]
  unfold multichainCount
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by rw [Fin.monotone_iff_le_succ])

omit [LocallyFiniteOrder α] in
open Classical in
/-- `(ζ - 1)(s,u)` is `1` if `s < u` and `0` otherwise. -/
@[enumerative_combinatorics "lem_3_6_p301_zeta_sub_one"]
theorem zeta_sub_one_apply [Ring 𝕜] (s u : α) :
    (zeta 𝕜 - 1 : IncidenceAlgebra 𝕜 α) s u = if s < u then 1 else 0 := by
  rw [IncidenceAlgebra.sub_apply, zeta_apply, one_apply]
  by_cases h : s = u
  · subst h
    simp
  · by_cases hle : s ≤ u
    · simp [h, hle, lt_of_le_of_ne hle h]
    · rw [if_neg hle, if_neg h, if_neg fun h' : s < u => hle h'.le, sub_zero]

/-- For `k ∈ ℕ` (`k = 0` included), `(ζ - 1)^k(s,u)` is the number of chains
`s = s₀ < s₁ < ⋯ < s_k = u` of length `k` from `s` to `u`. -/
@[enumerative_combinatorics "lem_3_6_p301_zeta_sub_one_pow"]
theorem zeta_sub_one_pow_apply [Ring 𝕜] (k : ℕ) (s u : α) :
    ((zeta 𝕜 - 1) ^ k : IncidenceAlgebra 𝕜 α) s u = chainCount s u k := by
  classical
  rw [pow_apply_eq_natCard_relChain (r := (· < ·)) (fun _ _ h => h.le) _
    (fun x y => by rw [zeta_sub_one_apply])]
  unfold chainCount
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by rw [Fin.strictMono_iff_lt_succ])

omit [DecidableEq α] [DecidableLE α] in
/-- A chain of length `k` from `u` to `v` takes its values in `[u,v]`. -/
private lemma mem_Icc_of_strictMono {k : ℕ} {u v : α} {f : Fin (k + 1) → α}
    (hf : StrictMono f ∧ f 0 = u ∧ f (Fin.last k) = v) (i : Fin (k + 1)) :
    f i ∈ Icc u v := by
  rw [mem_Icc, ← hf.2.1, ← hf.2.2]
  exact ⟨hf.1.monotone (Fin.zero_le i), hf.1.monotone (Fin.le_last i)⟩

/-- `(ζ - 1)^k(u,v) = 0` whenever `#[u,v] ≤ k` (a chain of length `k` has `k + 1` distinct
elements of `[u,v]`). -/
@[enumerative_combinatorics "lem_3_6_p301_zeta_sub_one_pow_eq_zero"]
theorem zeta_sub_one_pow_apply_eq_zero [Ring 𝕜] {k : ℕ} {u v : α} (h : #(Icc u v) ≤ k) :
    ((zeta 𝕜 - 1) ^ k : IncidenceAlgebra 𝕜 α) u v = 0 := by
  rw [zeta_sub_one_pow_apply, chainCount, Nat.card_eq_zero.2 (Or.inl ⟨fun f => ?_⟩),
    Nat.cast_zero]
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin (k + 1)))) f.1
    (fun i _ => mem_Icc_of_strictMono f.2 i) f.2.1.injective.injOn
  simp only [card_univ, Fintype.card_fin] at this
  omega

-- The locked statement keeps the book's hypothesis `u ≤ v`, which the proof does not need.
set_option linter.unusedVariables false in
/-- The book's form (p. 301): if `ℓ` is the length of the longest chain of `[s,t]`, then
`(ζ - 1)^k(u,v) = 0` for all `k > ℓ` and all `s ≤ u ≤ v ≤ t`. -/
@[enumerative_combinatorics "lem_3_6_p301_zeta_sub_one_pow_length"]
theorem zeta_sub_one_pow_apply_eq_zero_of_intervalLength_lt [Ring 𝕜] {k : ℕ} {s t u v : α}
    (hk : intervalLength s t < k) (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    ((zeta 𝕜 - 1) ^ k : IncidenceAlgebra 𝕜 α) u v = 0 := by
  rw [zeta_sub_one_pow_apply, chainCount, Nat.card_eq_zero.2 (Or.inl ⟨fun f => ?_⟩),
    Nat.cast_zero]
  have hmem : ∀ i, f.1 i ∈ Set.Icc s t := fun i => by
    have := mem_Icc.1 (mem_Icc_of_strictMono f.2 i)
    exact ⟨hsu.trans this.1, this.2.trans hvt⟩
  let p : LTSeries (Set.Icc s t) :=
    { length := k
      toFun := fun i => ⟨f.1 i, hmem i⟩
      step := Fin.strictMono_iff_lt_succ.1 f.2.1 }
  have hle : ((k : ℕ∞) : WithBot ℕ∞) ≤ Order.krullDim (Set.Icc s t) :=
    Order.LTSeries.length_le_krullDim p
  have hlt : Order.krullDim (Set.Icc s t) < ((Fintype.card (Set.Icc s t) : ℕ∞) : WithBot ℕ∞) :=
    Order.krullDim_lt_coe_iff.2 LTSeries.length_lt_card
  unfold intervalLength posetLength at hk
  generalize Order.krullDim (Set.Icc s t) = D at hle hlt hk
  induction D using WithBot.recBotCoe with
  | bot => exact absurd hle (by simp)
  | coe D =>
    induction D using ENat.recTopCoe with
    | top => exact absurd hlt (by simp)
    | coe n =>
      simp only [WithBot.unbotD_coe, ENat.toNat_natCast] at hk
      have : k ≤ n := by exact_mod_cast hle
      omega

/-! ### The inverse of `2 - ζ` (p. 301) -/

omit [LocallyFiniteOrder α] [DecidableEq α] [DecidableLE α] in
/-- Evaluation of a finite sum in the incidence algebra is the finite sum of the evaluations. -/
theorem incidenceAlgebra_sum_apply [AddCommMonoid 𝕜] {ι : Type*} (S : Finset ι)
    (f : ι → IncidenceAlgebra 𝕜 α) (a b : α) :
    (∑ i ∈ S, f i) a b = ∑ i ∈ S, f i a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi, sum_insert hi, IncidenceAlgebra.add_apply, ih]

/-- The total number of chains of `[u,v]` is the value at `(u,v)` of `∑_{k < M} (ζ - 1)^k` for
every `M ≥ #[u,v]`. -/
theorem totalChainCount_eq_sum_zeta_sub_one_pow_apply [Ring 𝕜] {M : ℕ} {u v : α}
    (hM : #(Icc u v) ≤ M) :
    (totalChainCount u v : 𝕜) =
      (∑ k ∈ range M, (zeta 𝕜 - 1) ^ k : IncidenceAlgebra 𝕜 α) u v := by
  rw [incidenceAlgebra_sum_apply, totalChainCount, Nat.cast_sum,
    ← sum_range_add_sum_Ico _ hM, sum_eq_zero (s := Ico _ _) fun k hk =>
    zeta_sub_one_pow_apply_eq_zero (mem_Ico.1 hk).1, add_zero]
  exact sum_congr rfl fun k _ => (zeta_sub_one_pow_apply k u v).symm

/-- `2 - ζ` is invertible in `I(P)`, and `(2 - ζ)⁻¹(s,t)` is the total number of chains
`s = s₀ < s₁ < ⋯ < s_k = t` from `s` to `t` (of any length `k`). Stated over any ring. -/
@[enumerative_combinatorics "lem_3_6_p301_two_sub_zeta_inv"]
theorem exists_two_sub_zeta_inv [Ring 𝕜] :
    ∃ g : IncidenceAlgebra 𝕜 α, (2 - zeta 𝕜) * g = 1 ∧ g * (2 - zeta 𝕜) = 1 ∧
      ∀ s t, g s t = totalChainCount s t := by
  set η : IncidenceAlgebra 𝕜 α := zeta 𝕜 - 1
  have h2 : (2 - zeta 𝕜 : IncidenceAlgebra 𝕜 α) = 1 - η := by
    rw [sub_sub_eq_add_sub, one_add_one_eq_two]
  let g : IncidenceAlgebra 𝕜 α :=
    ⟨fun s t => (totalChainCount s t : 𝕜), fun s t hst => by
      simp [totalChainCount, Icc_eq_empty hst]⟩
  have key : ∀ {s t u v : α}, s ≤ u → v ≤ t →
      g u v = (∑ k ∈ range #(Icc s t), η ^ k) u v := fun hsu hvt =>
    totalChainCount_eq_sum_zeta_sub_one_pow_apply (card_le_card (Icc_subset_Icc hsu hvt))
  rw [h2]
  refine ⟨g, ?_, ?_, fun _ _ => rfl⟩
  · ext s t hst
    have : ((1 - η) * g) s t = ((1 - η) * ∑ k ∈ range #(Icc s t), η ^ k) s t := by
      rw [mul_apply, mul_apply]
      exact sum_congr rfl fun x hx => by rw [key (mem_Icc.1 hx).1 le_rfl]
    rw [this, mul_neg_geom_sum, IncidenceAlgebra.sub_apply,
      zeta_sub_one_pow_apply_eq_zero le_rfl, sub_zero]
  · ext s t hst
    have : (g * (1 - η)) s t = ((∑ k ∈ range #(Icc s t), η ^ k) * (1 - η)) s t := by
      rw [mul_apply, mul_apply]
      exact sum_congr rfl fun x hx => by rw [key le_rfl (mem_Icc.1 hx).2]
    rw [this, geom_sum_mul_neg, IncidenceAlgebra.sub_apply,
      zeta_sub_one_pow_apply_eq_zero le_rfl, sub_zero]

end EnumerativeCombinatorics
