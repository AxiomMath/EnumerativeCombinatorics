/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.RotheDiagram
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

/-!
# Complete flags, Schubert cells and the Bruhat decomposition (Sections 1.10.2-1.10.3)

Complete flags of subspaces of `F_q^n`, their number `(n)!`, the `w`-reduced matrices and the
Schubert cells `Ω_w`, the flag map `ψ : GL(n, q) → F(n, q)` and the Bruhat cells `Γ_w`
(Stanley, *Enumerative Combinatorics* Vol. 1, Section 1.10, pp. 100-102).

Matrices are indexed from `0`; the permutation `w` sends row `i` to the column `w i` of its
leading `1`, as in the permutation matrix `Equiv.Perm.permMatrix`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- `A` is `w`-reduced: `A_{i, w(i)} = 1`, `A_{ij} = 0` for `j > w(i)`, and `A_{j, w(i)} = 0`
for `j > i`. -/
@[enumerative_combinatorics "def_1_10_p101_w_reduced"]
def IsWReduced (w : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i, A i (w i) = 1 ∧ (∀ j, w i < j → A i j = 0) ∧ (∀ j, i < j → A j (w i) = 0)

/-- The `w`-reduced matrices are those obtained from the permutation matrix `P_w` by replacing
the entries on the diagram `D_w` by arbitrary elements of `F_q`; there are `q^{inv(w)}`. -/
@[enumerative_combinatorics "lem_1_10_p101_card_w_reduced"]
theorem card_isWReduced (w : Equiv.Perm (Fin n)) :
    Nat.card {A : Matrix (Fin n) (Fin n) F // IsWReduced w A} =
      Fintype.card F ^ numInversions ⇑w := by
  classical
  let e : {A : Matrix (Fin n) (Fin n) F // IsWReduced w A} ≃ (rotheDiagram w → F) :=
    { toFun := fun A p => A.1 p.1.1 p.1.2
      invFun := fun f => ⟨fun i j => if j = w i then 1 else
          if h : (i, j) ∈ rotheDiagram w then f ⟨(i, j), h⟩ else 0, by
        intro i
        refine ⟨by simp, fun j hj => ?_, fun j hj => ?_⟩
        · have h1 : j ≠ w i := ne_of_gt hj
          have h2 : (i, j) ∉ rotheDiagram w := by
            simp [rotheDiagram, not_lt.mpr hj.le]
          simp [h1, h2]
        · have h1 : w i ≠ w j := fun h => (ne_of_lt hj) (w.injective h)
          have h2 : (j, w i) ∉ rotheDiagram w := by
            simp only [rotheDiagram, mem_filter, mem_univ, true_and,
              Equiv.symm_apply_apply, not_and, not_lt]
            exact fun _ => hj.le
          simp [h1, h2]⟩
      left_inv := by
        rintro ⟨A, hA⟩
        apply Subtype.ext
        funext i j
        dsimp only
        split_ifs with h1 h2
        · subst h1
          exact (hA i).1.symm
        · rfl
        · simp only [rotheDiagram, mem_filter, mem_univ, true_and, not_and, not_lt] at h2
          rcases lt_trichotomy j (w i) with hj | hj | hj
          · have h3 : w.symm j < i := lt_of_le_of_ne (h2 hj) (fun h => h1 (by simp [← h]))
            simpa using ((hA (w.symm j)).2.2 i h3).symm
          · exact absurd hj h1
          · exact ((hA i).2.1 j hj).symm
      right_inv := by
        intro f
        funext p
        obtain ⟨⟨i, j⟩, hp⟩ := p
        have hj : j ≠ w i := by
          simp only [rotheDiagram, mem_filter, mem_univ, true_and] at hp
          exact ne_of_lt hp.1
        simp [hj, hp] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, card_rotheDiagram]

/-- The sequence of row spaces `V_i = span{v_1, …, v_i}` of a matrix with rows `v_1, …, v_n`. -/
@[enumerative_combinatorics "def_1_10_p101_row_flag"]
def rowFlag (A : Matrix (Fin n) (Fin n) F) : Fin (n + 1) → Submodule F (Fin n → F) :=
  fun i => Submodule.span F (Set.range fun j : {j : Fin n // j.val < i} => A j)

omit [Fintype F] in
/-- If the vectors `a k` have a `1` in position `w k` and zeros to its right, with `w` injective,
and `k` maximizes `w k` among the `k` with `c k ≠ 0`, then `∑ c k • a k` has `c k` in position
`w k` and zeros to its right. -/
theorem sum_smul_apply_of_pivot {ι : Type*} [Fintype ι] {w : ι → Fin n} {a : ι → Fin n → F}
    (h1 : ∀ k, a k (w k) = 1) (h2 : ∀ k j, w k < j → a k j = 0) (hw : Function.Injective w)
    (c : ι → F) (k : ι) (hmax : ∀ k', c k' ≠ 0 → w k' ≤ w k) :
    (∑ k', c k' • a k') (w k) = c k ∧ ∀ j, w k < j → (∑ k', c k' • a k') j = 0 := by
  constructor
  · rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [h1]
    · intro k' _ hk'
      by_cases hc : c k' = 0
      · simp [hc]
      · have : w k' < w k := lt_of_le_of_ne (hmax k' hc) (fun h => hk' (hw h))
        simp [h2 k' (w k) this]
    · simp
  · intro j hj
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k' _
    by_cases hc : c k' = 0
    · simp [hc]
    · simp [h2 k' j (lt_of_le_of_lt (hmax k' hc) hj)]

omit [Fintype F] in
/-- A nonzero combination of vectors with distinct pivots `w k` has its last nonzero entry at
some `w k` with `c k ≠ 0`, where it equals `c k`. -/
theorem exists_sum_smul_apply_of_pivot {ι : Type*} [Fintype ι] {w : ι → Fin n}
    {a : ι → Fin n → F}
    (h1 : ∀ k, a k (w k) = 1) (h2 : ∀ k j, w k < j → a k j = 0) (hw : Function.Injective w)
    (c : ι → F) (hc : c ≠ 0) :
    ∃ k, c k ≠ 0 ∧ (∑ k', c k' • a k') (w k) = c k ∧
      ∀ j, w k < j → (∑ k', c k' • a k') j = 0 := by
  classical
  have hne : (univ.filter fun k => c k ≠ 0).Nonempty :=
    (Function.ne_iff.mp hc).imp fun _ hk => by simpa using hk
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ w hne
  simp only [mem_filter, mem_univ, true_and] at hk
  exact ⟨k, hk, sum_smul_apply_of_pivot h1 h2 hw c k
    (fun k' hk' => hmax k' (by simpa using hk'))⟩

omit [Fintype F] in
/-- A combination of vectors with distinct pivots `w k` that vanishes at every `w k` is
trivial. -/
theorem eq_zero_of_sum_smul_apply_pivot_eq_zero {ι : Type*} [Fintype ι] {w : ι → Fin n}
    {a : ι → Fin n → F}
    (h1 : ∀ k, a k (w k) = 1) (h2 : ∀ k j, w k < j → a k j = 0) (hw : Function.Injective w)
    (c : ι → F) (hx : ∀ k, (∑ k', c k' • a k') (w k) = 0) : c = 0 := by
  by_contra hc
  obtain ⟨k, hk, h, -⟩ := exists_sum_smul_apply_of_pivot h1 h2 hw c hc
  exact hk (h ▸ hx k)

omit [Fintype F] in
/-- The rows `v_k` of a `w`-reduced matrix have distinct pivots: if `k` maximizes `w(k)` among the
`k` with `c_k ≠ 0`, then `x = ∑ c_k v_k` has `x_{w(k)} = c_k` and `x_j = 0` for `j > w(k)`. -/
@[enumerative_combinatorics "lem_1_10_p101_w_reduced_pivot"]
theorem IsWReduced.sum_smul_row {w : Equiv.Perm (Fin n)} {A : Matrix (Fin n) (Fin n) F}
    (hA : IsWReduced w A) (c : Fin n → F) (k : Fin n) (hk : c k ≠ 0)
    (hmax : ∀ k', c k' ≠ 0 → w k' ≤ w k) :
    (∑ k', c k' • A k') (w k) = c k ∧ ∀ j, w k < j → (∑ k', c k' • A k') j = 0 := by
  -- `hk` is part of the locked statement but not needed by the proof.
  have _ := hk
  exact sum_smul_apply_of_pivot (fun i => (hA i).1) (fun i => (hA i).2.1) w.injective c k hmax

omit [Fintype F] in
/-- The vectors of `rowFlag A i` (for `A` `w`-reduced) whose last nonzero entry is at `p` exist
exactly when `p = w k` for some `k < i`. -/
theorem IsWReduced.exists_mem_rowFlag_pivot_iff {w : Equiv.Perm (Fin n)}
    {A : Matrix (Fin n) (Fin n) F} (hA : IsWReduced w A) (i : Fin (n + 1)) (p : Fin n) :
    (∃ x ∈ rowFlag A i, x p ≠ 0 ∧ ∀ j, p < j → x j = 0) ↔ ∃ k : Fin n, k.val < i ∧ w k = p := by
  constructor
  · rintro ⟨x, hx, hxp, hxr⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hxp
    obtain ⟨k, hk, hk1, hk2⟩ := exists_sum_smul_apply_of_pivot
      (w := fun k : {j : Fin n // j.val < i} => w k) (a := fun k => A k)
      (fun k => (hA k).1) (fun k => (hA k).2.1) (fun k l h => Subtype.ext (w.injective h)) c hc
    refine ⟨k.1, k.2, ?_⟩
    rcases lt_trichotomy (w k) p with h | h | h
    · exact absurd (hk2 p h) hxp
    · exact h
    · exact absurd (hxr _ h) (by rwa [hk1])
  · rintro ⟨k, hk, rfl⟩
    exact ⟨A k, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩, by simp [(hA k).1], (hA k).2.1⟩

omit [Fintype F] in
/-- A `w`-reduced matrix is determined, together with `w`, by its row flag. -/
theorem IsWReduced.eq_of_rowFlag_eq {w w' : Equiv.Perm (Fin n)}
    {A A' : Matrix (Fin n) (Fin n) F} (hA : IsWReduced w A) (hA' : IsWReduced w' A')
    (h : rowFlag A = rowFlag A') : w = w' ∧ A = A' := by
  have key : ∀ (i : Fin (n + 1)) (p : Fin n),
      (∃ k : Fin n, k.val < i ∧ w k = p) ↔ ∃ k : Fin n, k.val < i ∧ w' k = p := by
    intro i p
    rw [← hA.exists_mem_rowFlag_pivot_iff, ← hA'.exists_mem_rowFlag_pivot_iff, h]
  have hww : w = w' := by
    ext k
    obtain ⟨k', hk', he'⟩ := (key k.succ (w k)).mp ⟨k, by simp, rfl⟩
    simp only [Fin.val_succ] at hk'
    rcases Nat.lt_or_ge k'.val k.val with hlt | hge
    · obtain ⟨k'', hk'', he''⟩ := (key k'.succ (w' k')).mpr ⟨k', by simp, rfl⟩
      simp only [Fin.val_succ] at hk''
      rw [he'] at he''
      obtain rfl := w.injective he''
      omega
    · obtain rfl : k' = k := Fin.ext (by omega)
      exact congrArg Fin.val he'.symm
  subst hww
  refine ⟨rfl, ?_⟩
  funext i
  have hx : A i - A' i ∈ rowFlag A i.succ := by
    refine sub_mem (Submodule.subset_span ⟨⟨i, by simp⟩, rfl⟩) ?_
    rw [h]
    exact Submodule.subset_span ⟨⟨i, by simp⟩, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
  have hc0 := eq_zero_of_sum_smul_apply_pivot_eq_zero
      (w := fun k : {j : Fin n // j.val < i.succ} => w k) (a := fun k => A k)
      (fun k => (hA k).1) (fun k => (hA k).2.1) (fun k l h => Subtype.ext (w.injective h)) c
      (by
        rintro ⟨k, hk⟩
        rw [hc]
        simp only [Fin.val_succ] at hk
        rcases Nat.lt_or_ge k.val i.val with hlt | hge
        · simp [(hA k).2.2 i hlt, (hA' k).2.2 i hlt]
        · obtain rfl : k = i := Fin.ext (by omega)
          simp [(hA k).1, (hA' k).1])
  subst hc0
  simp only [Pi.zero_apply, zero_smul, sum_const_zero] at hc
  exact sub_eq_zero.mp hc.symm

omit [Fintype F] in
/-- A nonzero vector has a last nonzero entry. -/
theorem exists_apply_ne_zero_forall_gt_eq_zero {x : Fin n → F} (hx : x ≠ 0) :
    ∃ p, x p ≠ 0 ∧ ∀ j, p < j → x j = 0 := by
  classical
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (univ.filter fun j => x j ≠ 0) id
    ((Function.ne_iff.mp hx).imp fun _ hj => by simpa using hj)
  simp only [mem_filter, mem_univ, true_and, id_eq] at hp hmax
  exact ⟨p, hp, fun j hj => not_not.mp fun h => absurd hj (not_lt.mpr (hmax j h))⟩

omit [Fintype F] in
/-- Given vectors `a k` with distinct pivots `w k`, every vector `y` can be corrected by an
element of their span so as to vanish at every pivot. -/
theorem exists_mem_span_sub_apply_pivot_eq_zero {ι : Type*} [Finite ι] {w : ι → Fin n}
    {a : ι → Fin n → F}
    (h1 : ∀ k, a k (w k) = 1) (h2 : ∀ k j, w k < j → a k j = 0) (hw : Function.Injective w)
    (y : Fin n → F) :
    ∃ v ∈ Submodule.span F (Set.range a), ∀ k, (y - v) (w k) = 0 := by
  classical
  have := Fintype.ofFinite ι
  let M : Matrix ι ι F := fun k k' => a k' (w k)
  have hMv : ∀ (d : ι → F) (k : ι), (∑ k', d k' • a k') (w k) = (M.mulVec d) k := by
    intro d k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, M, mul_comm]
  have hM : Function.Injective M.mulVec := by
    intro d d' hd
    have h0 : M.mulVec (d - d') = 0 := by rw [Matrix.mulVec_sub, hd, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_sum_smul_apply_pivot_eq_zero h1 h2 hw (d - d')
      (fun k => by rw [hMv, h0]; rfl))
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hM)) (fun k => y (w k))
  refine ⟨∑ k', c k' • a k', Submodule.sum_mem _ fun k' _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k', rfl⟩), fun k => ?_⟩
  rw [Pi.sub_apply, hMv, hc]
  exact sub_self _

omit [Fintype F] in
/-- If the first `m` vectors `b j` span `U`, and `U ≤ W` has codimension one with
`b m ∈ W \ U`, then the first `m + 1` vectors `b j` span `W`. -/
theorem span_range_lt_succ_eq {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {b : Fin n → E} {m : ℕ} (hm : m < n) {U W : Submodule F E}
    (hU : Submodule.span F (Set.range fun j : {j : Fin n // j.val < m} => b j) = U)
    (hUW : U ≤ W) (hW : Module.finrank F W = Module.finrank F U + 1) (hb : b ⟨m, hm⟩ ∈ W)
    (hb' : b ⟨m, hm⟩ ∉ U) :
    Submodule.span F (Set.range fun j : {j : Fin n // j.val < m + 1} => b j) = W := by
  subst hU
  have hUS : Submodule.span F (Set.range fun j : {j : Fin n // j.val < m} => b j) <
      Submodule.span F (Set.range fun j : {j : Fin n // j.val < m + 1} => b j) := by
    refine lt_of_le_of_ne (Submodule.span_mono ?_) fun h => hb' ?_
    · rintro _ ⟨j, rfl⟩
      exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, rfl⟩
    · rw [h]
      exact Submodule.subset_span ⟨⟨⟨m, hm⟩, Nat.lt_succ_self m⟩, rfl⟩
  have hSW : Submodule.span F (Set.range fun j : {j : Fin n // j.val < m + 1} => b j) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change b j.1 ∈ W
    by_cases hj : j.1.val < m
    · exact hUW (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)
    · have := j.2
      rwa [show j.1 = ⟨m, hm⟩ from Fin.ext (show j.1.val = m by omega)]
  have := Submodule.finrank_lt_finrank_of_lt hUS
  have := Submodule.finrank_mono hSW
  exact Submodule.eq_of_le_of_finrank_eq hSW (by omega)

omit [Fintype F] in
/-- One step of the construction of the canonical basis of a complete flag: a vector
`x ∈ V_{m+1} \ V_m` vanishing at the first `m` pivots extends the first `m` rows. -/
private theorem exists_partial_canonicalBasis_succ (V : CompleteFlag F n) {m : ℕ} (hmn : m < n)
    {w : Fin n → Fin n} {a : Fin n → Fin n → F}
    (hinj : ∀ k l : Fin n, k.val < m → l.val < m → w k = w l → k = l)
    (hrow : ∀ k : Fin n, k.val < m → a k (w k) = 1 ∧ (∀ j, w k < j → a k j = 0) ∧
      ∀ l, l < k → a k (w l) = 0)
    (hspan : ∀ (i : ℕ) (hi : i ≤ m),
      Submodule.span F (Set.range fun j : {j : Fin n // j.val < i} => a j) = V.1 ⟨i, by omega⟩)
    {x : Fin n → F} (hx1 : x ∈ V.1 ⟨m + 1, by omega⟩) (hx0 : x ∉ V.1 ⟨m, by omega⟩)
    (hxw : ∀ k : Fin n, k.val < m → x (w k) = 0) {p : Fin n} (hp : x p ≠ 0)
    (hpr : ∀ j, p < j → x j = 0) :
    ∃ (w : Fin n → Fin n) (a : Fin n → Fin n → F),
      (∀ k l : Fin n, k.val < m + 1 → l.val < m + 1 → w k = w l → k = l) ∧
      (∀ k : Fin n, k.val < m + 1 → a k (w k) = 1 ∧ (∀ j, w k < j → a k j = 0) ∧
        ∀ l, l < k → a k (w l) = 0) ∧
      ∀ (i : ℕ) (hi : i ≤ m + 1),
        Submodule.span F (Set.range fun j : {j : Fin n // j.val < i} => a j) =
          V.1 ⟨i, by omega⟩ := by
  refine ⟨fun k => if k.val < m then w k else p,
    fun k => if k.val < m then a k else (x p)⁻¹ • x, ?_, ?_, ?_⟩
  · intro k l hk hl he
    by_cases hk' : k.val < m <;> by_cases hl' : l.val < m <;> simp only [hk', hl', if_true,
      if_false] at he
    · exact hinj k l hk' hl' he
    · exact absurd (he ▸ hxw k hk') hp
    · exact absurd (he ▸ hxw l hl') hp
    · exact Fin.ext (by omega)
  · intro k hk
    by_cases hk' : k.val < m
    · simp only [hk', if_true]
      obtain ⟨r1, r2, r3⟩ := hrow k hk'
      refine ⟨r1, r2, fun l hl => ?_⟩
      have : l.val < m := lt_trans (Fin.lt_def.mp hl) hk'
      simp only [this, if_true]
      exact r3 l hl
    · simp only [hk', if_false]
      refine ⟨by simp [inv_mul_cancel₀ hp], fun j hj => by simp [hpr j hj], fun l hl => ?_⟩
      have : l.val < m := by have := Fin.lt_def.mp hl; omega
      simp [this, hxw l this]
  · intro i hi
    by_cases hi' : i ≤ m
    · rw [← hspan i hi']
      congr 2
      funext j
      simp [show j.1.val < m by omega]
    · obtain rfl : i = m + 1 := by omega
      have hfm : Module.finrank F (V.1 ⟨m, by omega⟩) = m := V.2.2 _
      have hfm1 : Module.finrank F (V.1 ⟨m + 1, by omega⟩) = m + 1 := V.2.2 _
      refine span_range_lt_succ_eq hmn (U := V.1 ⟨m, by omega⟩)
        (b := fun k => if k.val < m then a k else (x p)⁻¹ • x) ?_
        (V.2.1 (Fin.mk_le_mk.mpr (Nat.le_succ m))) (by rw [hfm, hfm1]) ?_ ?_
      · rw [← hspan m le_rfl]
        congr 2
        funext j
        simp [j.2]
      · simp only [lt_irrefl, if_false]
        exact Submodule.smul_mem _ _ hx1
      · simp only [lt_irrefl, if_false]
        refine fun h => hx0 ?_
        have := Submodule.smul_mem _ (x p) h
        rwa [smul_smul, mul_inv_cancel₀ hp, one_smul] at this

omit [Fintype F] in
/-- The partial construction of the canonical basis of a complete flag: the first `m` rows. -/
private theorem exists_partial_canonicalBasis (V : CompleteFlag F n) (m : ℕ) (hm : m ≤ n) :
    ∃ (w : Fin n → Fin n) (a : Fin n → Fin n → F),
      (∀ k l : Fin n, k.val < m → l.val < m → w k = w l → k = l) ∧
      (∀ k : Fin n, k.val < m → a k (w k) = 1 ∧ (∀ j, w k < j → a k j = 0) ∧
        ∀ l, l < k → a k (w l) = 0) ∧
      ∀ (i : ℕ) (hi : i ≤ m),
        Submodule.span F (Set.range fun j : {j : Fin n // j.val < i} => a j) =
          V.1 ⟨i, by omega⟩ := by
  classical
  induction m with
  | zero =>
    refine ⟨id, 0, fun k _ hk => absurd hk (Nat.not_lt_zero _),
      fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    have h0 : Set.range (fun j : {j : Fin n // j.val < 0} => (0 : Fin n → Fin n → F) j) = ∅ := by
      ext x
      simp
    rw [h0, Submodule.span_empty]
    exact (Submodule.finrank_eq_zero.mp (V.2.2 ⟨0, by omega⟩)).symm
  | succ m ih =>
    obtain ⟨w, a, hinj, hrow, hspan⟩ := ih (by omega)
    have hfm : Module.finrank F (V.1 ⟨m, by omega⟩) = m := V.2.2 _
    have hfm1 : Module.finrank F (V.1 ⟨m + 1, by omega⟩) = m + 1 := V.2.2 _
    have hle : V.1 ⟨m, by omega⟩ ≤ V.1 ⟨m + 1, by omega⟩ :=
      V.2.1 (Fin.mk_le_mk.mpr (Nat.le_succ m))
    have hlt : V.1 ⟨m, by omega⟩ < V.1 ⟨m + 1, by omega⟩ := by
      refine lt_of_le_of_ne hle fun h => ?_
      rw [h] at hfm
      omega
    obtain ⟨y, hy1, hy0⟩ := SetLike.exists_of_lt hlt
    obtain ⟨v, hv, hxw⟩ := exists_mem_span_sub_apply_pivot_eq_zero
      (w := fun k : {j : Fin n // j.val < m} => w k) (a := fun k => a k)
      (fun k => (hrow k k.2).1) (fun k => (hrow k k.2).2.1)
      (fun k l h => Subtype.ext (hinj k l k.2 l.2 h)) y
    rw [hspan m le_rfl] at hv
    obtain ⟨p, hp, hpr⟩ := exists_apply_ne_zero_forall_gt_eq_zero (x := y - v)
      fun h => hy0 (by rwa [sub_eq_zero.mp h])
    exact exists_partial_canonicalBasis_succ V (by omega) hinj hrow hspan (sub_mem hy1 (hle hv))
      (fun h => hy0 (by simpa using add_mem h hv)) (fun k hk => hxw ⟨k, hk⟩) hp hpr

omit [Fintype F] in
/-- Each complete flag has a unique `w`-reduced basis: a unique pair `(w, A)` with `A`
`w`-reduced and `V_i = span{v_1, …, v_i}` for the rows `v_i` of `A`. -/
@[enumerative_combinatorics "lem_1_10_p101_canonical_basis"]
theorem existsUnique_isWReduced_rowFlag (V : CompleteFlag F n) :
    ∃! p : Equiv.Perm (Fin n) × Matrix (Fin n) (Fin n) F,
      IsWReduced p.1 p.2 ∧ rowFlag p.2 = V.1 := by
  obtain ⟨w, a, hinj, hrow, hspan⟩ := exists_partial_canonicalBasis V n le_rfl
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective w (Finite.injective_iff_bijective.mp fun k l h => hinj k l k.2 l.2 h)
  have hP : IsWReduced σ a ∧ rowFlag a = V.1 := by
    refine ⟨fun i => ⟨(hrow i i.2).1, (hrow i i.2).2.1, fun j hj => (hrow j j.2).2.2 i hj⟩, ?_⟩
    funext i
    exact hspan i.val (by have := i.isLt; omega)
  refine ⟨(σ, a), hP, ?_⟩
  rintro ⟨w', A'⟩ ⟨hA', hV'⟩
  exact Prod.ext_iff.mpr (hA'.eq_of_rowFlag_eq hP.1 (hV'.trans hP.2.symm))

/-- The Schubert cell `Ω_w`: the complete flags whose canonical basis is `w`-reduced. -/
@[enumerative_combinatorics "def_1_10_p101_schubert_cell"]
def schubertCell (w : Equiv.Perm (Fin n)) : Set (CompleteFlag F n) :=
  {V | ∃ A, IsWReduced w A ∧ rowFlag A = V.1}

omit [Fintype F] in
/-- (1.115): `F(n, q)` is the disjoint union of the Schubert cells `Ω_w`, `w ∈ S_n`. -/
@[enumerative_combinatorics "lem_1_10_p101_schubert_disjoint_union"]
theorem existsUnique_mem_schubertCell (V : CompleteFlag F n) :
    ∃! w : Equiv.Perm (Fin n), V ∈ schubertCell w := by
  obtain ⟨⟨w, A⟩, ⟨hA, hV⟩, -⟩ := existsUnique_isWReduced_rowFlag V
  refine ⟨w, ⟨A, hA, hV⟩, ?_⟩
  rintro w' ⟨A', hA', hV'⟩
  exact (hA'.eq_of_rowFlag_eq hA (hV'.trans hV.symm)).1

omit [Fintype F] in
/-- The row flag of a `w`-reduced matrix is a complete flag. -/
theorem IsWReduced.monotone_rowFlag_and_finrank {w : Equiv.Perm (Fin n)}
    {A : Matrix (Fin n) (Fin n) F} (hA : IsWReduced w A) :
    Monotone (rowFlag A) ∧ ∀ i, Module.finrank F (rowFlag A i) = i := by
  refine ⟨fun i i' h => Submodule.span_mono ?_, fun i => ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 (Fin.le_def.mp h)⟩, rfl⟩
  · have hli : LinearIndependent F (fun j : {j : Fin n // j.val < i} => A j) := by
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      have := eq_zero_of_sum_smul_apply_pivot_eq_zero
        (w := fun k : {j : Fin n // j.val < i} => w k) (a := fun k => A k)
        (fun k => (hA k).1) (fun k => (hA k).2.1) (fun k l h => Subtype.ext (w.injective h)) g
        (fun k => by rw [hg]; rfl)
      exact congrFun this
    rw [rowFlag, finrank_span_eq_card hli,
      ← Fintype.card_congr (Fin.castLEquiv (by have := i.isLt; omega : (i : ℕ) ≤ n)),
      Fintype.card_fin]

/-- `#Ω_w = q^{inv(w)}`. -/
@[enumerative_combinatorics "lem_1_10_p102_schubert_card"]
theorem card_schubertCell (w : Equiv.Perm (Fin n)) :
    Nat.card (schubertCell (F := F) w) = Fintype.card F ^ numInversions ⇑w := by
  rw [← card_isWReduced w]
  symm
  let f : {A : Matrix (Fin n) (Fin n) F // IsWReduced w A} → schubertCell (F := F) w :=
    fun A => ⟨(Subtype.mk (rowFlag A.1) A.2.monotone_rowFlag_and_finrank : CompleteFlag F n),
      A.1, A.2, rfl⟩
  refine Nat.card_eq_of_bijective f ⟨fun A A' h => ?_, ?_⟩
  · exact Subtype.ext (A.2.eq_of_rowFlag_eq A'.2
      (congrArg (fun V : schubertCell (F := F) w => V.1.1) h)).2
  · rintro ⟨V, A, hA, hV⟩
    exact ⟨⟨A, hA⟩, Subtype.ext (Subtype.ext hV)⟩

omit [Fintype F] in
/-- Each Schubert cell `Ω_w` is finite. -/
theorem finite_schubertCell [Finite F] (w : Equiv.Perm (Fin n)) :
    Finite (schubertCell (F := F) w) :=
  have := Fintype.ofFinite F
  Nat.finite_of_card_ne_zero <| by
    rw [card_schubertCell]
    exact pow_ne_zero _ Fintype.card_ne_zero

/-- Proposition 1.10.12: the number `f(n, q)` of complete flags of `F_q^n` is `(n)!`. -/
@[enumerative_combinatorics "prop_1_10_12"]
theorem card_completeFlag (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (CompleteFlag F n) = (qFactorial ℕ n).eval (Fintype.card F) := by
  classical
  let g : CompleteFlag F n → Equiv.Perm (Fin n) := fun V =>
    (existsUnique_mem_schubertCell V).exists.choose
  have hg : ∀ V w, V ∈ schubertCell w ↔ g V = w := by
    intro V w
    have hV := (existsUnique_mem_schubertCell V).exists.choose_spec
    refine ⟨(existsUnique_mem_schubertCell V).unique hV, ?_⟩
    rintro rfl
    exact hV
  let e : (Σ w : Equiv.Perm (Fin n), schubertCell (F := F) w) ≃ CompleteFlag F n :=
    (Equiv.sigmaCongrRight fun w => Equiv.subtypeEquivRight fun V => hg V w).trans
      (Equiv.sigmaFiberEquiv g)
  have : ∀ w : Equiv.Perm (Fin n), Finite (schubertCell (F := F) w) := finite_schubertCell
  rw [← Nat.card_congr e, Nat.card_sigma]
  simp only [card_schubertCell]
  rw [← sum_X_pow_numInversions ℕ n, Polynomial.eval_finsetSum]
  simp

omit [Fintype F] in
/-- The `i`-th space of `rowFlag A` is the span of the rows `A j` with `j < i`. -/
theorem rowFlag_apply (A : Matrix (Fin n) (Fin n) F) (i : Fin (n + 1)) :
    rowFlag A i = Submodule.span F ((fun j => A j) '' {j | j.val < i}) := by
  rw [Set.image_eq_range]
  rfl

omit [Fintype F] in
/-- The row spaces `rowFlag A` form an increasing chain of subspaces. -/
theorem rowFlag_monotone (A : Matrix (Fin n) (Fin n) F) : Monotone (rowFlag A) := by
  intro i i' h
  rw [rowFlag_apply, rowFlag_apply]
  exact Submodule.span_mono (Set.image_mono fun j (hj : j.val < i) =>
    lt_of_lt_of_le hj (Fin.le_iff_val_le_val.mp h))

omit [Fintype F] in
/-- The row `A i` lies in the `(i + 1)`-st row space of `A`. -/
theorem row_mem_rowFlag_succ (A : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    A i ∈ rowFlag A i.succ :=
  Submodule.subset_span ⟨⟨i, by simp⟩, rfl⟩

omit [Fintype F] in
/-- The `(i + 1)`-st row space of `A` is spanned by the row `A i` together with the rows
`A j` for `j < i`. -/
theorem rowFlag_succ (A : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    rowFlag A i.succ =
      Submodule.span F (insert (A i) ((fun j => A j) '' {j | j.val < (i.castSucc : ℕ)})) := by
  rw [rowFlag_apply]
  have : {j : Fin n | j.val < i.succ} = insert i {j | j.val < (i.castSucc : ℕ)} := by
    ext j
    simp only [Fin.val_succ, Set.mem_ofPred_eq, Fin.val_castSucc, Set.mem_insert_iff, Fin.ext_iff]
    omega
  rw [this, Set.image_insert_eq]

omit [Fintype F] in
/-- For an invertible matrix `A`, the `i`-th row space of `A` has dimension `i`. -/
theorem finrank_rowFlag_of_isUnit {A : Matrix (Fin n) (Fin n) F} (hA : IsUnit A)
    (i : Fin (n + 1)) : Module.finrank F (rowFlag A i) = i := by
  have hli : LinearIndependent F A.row := Matrix.linearIndependent_rows_iff_isUnit.2 hA
  have := finrank_span_eq_card
    (hli.comp (fun j : {j : Fin n // j.val < i} => j.1) Subtype.val_injective)
  rwa [Fintype.card_fin_lt_of_le (Nat.lt_succ_iff.mp i.2)] at this

omit [Fintype F] in
/-- A matrix whose row spaces form a complete flag is invertible. -/
theorem isUnit_of_rowFlag_eq {M : Matrix (Fin n) (Fin n) F} {V : CompleteFlag F n}
    (h : rowFlag M = V.1) : IsUnit M := by
  rw [← Matrix.linearIndependent_rows_iff_isUnit]
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  have htop : V.1 (Fin.last n) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [V.2.2]; simp)
  rw [← htop, ← h, rowFlag_apply]
  refine Submodule.span_mono ?_
  rintro _ ⟨j, -, rfl⟩
  exact ⟨j, rfl⟩

omit [Fintype F] in
/-- The row spaces of `M` form the complete flag `V` if and only if each row `M i` lies in
`V_{i+1}` but not in `V_i`. -/
theorem rowFlag_eq_iff (M : Matrix (Fin n) (Fin n) F) (V : CompleteFlag F n) :
    rowFlag M = V.1 ↔ ∀ i : Fin n, M i ∈ V.1 i.succ ∧ M i ∉ V.1 i.castSucc := by
  constructor
  · rintro h i
    refine ⟨h ▸ row_mem_rowFlag_succ M i, fun hm => ?_⟩
    have h1 : rowFlag M i.succ = rowFlag M i.castSucc := by
      rw [rowFlag_succ, Submodule.span_insert_eq_span, rowFlag_apply]
      rwa [← rowFlag_apply, h]
    have h2 : Module.finrank F (rowFlag M i.succ) = Module.finrank F (rowFlag M i.castSucc) := by
      rw [h1]
    rw [h, V.2.2, V.2.2] at h2
    simp at h2
  · intro hM
    funext i
    induction i using Fin.induction with
    | zero =>
      have : V.1 0 = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using V.2.2 0)
      rw [this, rowFlag_apply]
      simp [Set.image_empty]
    | succ i ih =>
      have hle : rowFlag M i.succ ≤ V.1 i.succ := by
        rw [rowFlag_succ, Submodule.span_insert, ← rowFlag_apply, ih]
        exact sup_le (Submodule.span_singleton_le_iff_mem _ _ |>.mpr (hM i).1)
          (V.2.1 (Fin.castSucc_le_succ i))
      refine Submodule.eq_of_le_of_finrank_le hle ?_
      have hlt : V.1 i.castSucc < rowFlag M i.succ := by
        rw [← ih]
        refine lt_of_le_of_ne (rowFlag_monotone M (Fin.castSucc_le_succ i)) fun heq => (hM i).2 ?_
        rw [← ih, heq]
        exact row_mem_rowFlag_succ M i
      have := Submodule.finrank_lt_finrank_of_lt hlt
      rw [V.2.2] at this
      rw [V.2.2]
      simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
      omega

/-- `∏_{i < n} (q^{i+1} - q^i) = q^{C(n,2)} (q-1)^n`. -/
theorem prod_pow_succ_sub_pow (q n : ℕ) :
    ∏ i : Fin n, (q ^ (i.val + 1) - q ^ i.val) = q ^ n.choose 2 * (q - 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.choose_succ_succ', Nat.choose_one_right]
    rw [pow_succ q n, ← Nat.mul_sub_one, pow_add, pow_succ]
    ring

/-- The fibres of `ψ : GL(n, q) → F(n, q)`, `A ↦ (span{v_1, …, v_i})_i`, have
`q^{C(n,2)} (q-1)^n` elements. -/
@[enumerative_combinatorics "lem_1_10_p102_flag_fiber"]
theorem card_rowFlag_eq (V : CompleteFlag F n) :
    Nat.card {A : GL (Fin n) F // rowFlag (A : Matrix (Fin n) (Fin n) F) = V.1} =
      Fintype.card F ^ n.choose 2 * (Fintype.card F - 1) ^ n := by
  classical
  have e : {A : GL (Fin n) F // rowFlag (A : Matrix (Fin n) (Fin n) F) = V.1} ≃
      {M : Matrix (Fin n) (Fin n) F // rowFlag M = V.1} :=
    Equiv.ofBijective (fun A => ⟨A.1, A.2⟩) ⟨fun A B h => Subtype.ext (Units.ext
      (congrArg Subtype.val h)), fun M => ⟨⟨(isUnit_of_rowFlag_eq M.2).unit, M.2⟩, rfl⟩⟩
  rw [Nat.card_congr e]
  have e2 : {M : Matrix (Fin n) (Fin n) F // rowFlag M = V.1} ≃
      ∀ i : Fin n, ↥((V.1 i.succ : Set (Fin n → F)) \ V.1 i.castSucc) :=
    (Equiv.subtypeEquivRight fun M => rowFlag_eq_iff M V).trans
      (Equiv.subtypePiEquivPi (p := fun (i : Fin n) (v : Fin n → F) =>
        v ∈ (V.1 i.succ : Set (Fin n → F)) \ V.1 i.castSucc))
  rw [Nat.card_congr e2, Nat.card_pi, ← prod_pow_succ_sub_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.card_coe_set_eq, Set.ncard_sdiff (SetLike.coe_subset_coe.mpr
    (V.2.1 (Fin.castSucc_le_succ i))), ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  change Nat.card (V.1 i.succ) - Nat.card (V.1 i.castSucc) = _
  rw [Module.natCard_eq_pow_finrank (K := F) (V := V.1 i.succ),
    Module.natCard_eq_pow_finrank (K := F) (V := V.1 i.castSucc), V.2.2, V.2.2,
    Nat.card_eq_fintype_card]
  simp

/-- The Bruhat cell `Γ_w = ψ⁻¹(Ω_w)`. -/
@[enumerative_combinatorics "def_1_10_p102_bruhat_cell"]
def bruhatCell (w : Equiv.Perm (Fin n)) : Set (GL (Fin n) F) :=
  {A | ∃ V ∈ schubertCell w, rowFlag (A : Matrix (Fin n) (Fin n) F) = V.1}

/-- The complete flag `ψ(A)` of row spaces of an invertible matrix `A`. -/
def rowCompleteFlag (A : GL (Fin n) F) : CompleteFlag F n :=
  ⟨rowFlag (A : Matrix (Fin n) (Fin n) F), rowFlag_monotone _,
    finrank_rowFlag_of_isUnit A.isUnit⟩

omit [Fintype F] in
/-- `A ∈ Γ_w` if and only if the flag `ψ(A)` lies in the Schubert cell `Ω_w`. -/
theorem mem_bruhatCell_iff_mem_schubertCell (w : Equiv.Perm (Fin n)) (A : GL (Fin n) F) :
    A ∈ bruhatCell w ↔ rowCompleteFlag A ∈ schubertCell w := by
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨V, hV, h⟩
  rwa [show rowCompleteFlag A = V from Subtype.ext h]

omit [Fintype F] in
/-- (1.116), the Bruhat decomposition: `GL(n, q)` is the disjoint union of the `Γ_w`. -/
@[enumerative_combinatorics "lem_1_10_p102_bruhat_decomp"]
theorem existsUnique_mem_bruhatCell (A : GL (Fin n) F) :
    ∃! w : Equiv.Perm (Fin n), A ∈ bruhatCell w := by
  simp only [mem_bruhatCell_iff_mem_schubertCell]
  exact existsUnique_mem_schubertCell _

/-- `#Γ_w = q^{C(n,2)} (q-1)^n q^{inv(w)}`. -/
@[enumerative_combinatorics "lem_1_10_p102_bruhat"]
theorem card_bruhatCell (w : Equiv.Perm (Fin n)) :
    Nat.card (bruhatCell (F := F) w) =
      Fintype.card F ^ n.choose 2 * (Fintype.card F - 1) ^ n *
        Fintype.card F ^ numInversions ⇑w := by
  classical
  have hfin := finite_schubertCell (F := F) w
  have := Fintype.ofFinite (schubertCell (F := F) w)
  let f : bruhatCell (F := F) w → schubertCell (F := F) w := fun A =>
    ⟨rowCompleteFlag A.1, (mem_bruhatCell_iff_mem_schubertCell w A.1).1 A.2⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have hfib : ∀ V, Nat.card {A // f A = V} =
      Fintype.card F ^ n.choose 2 * (Fintype.card F - 1) ^ n := by
    intro V
    rw [← card_rowFlag_eq V.1]
    exact Nat.card_congr
      { toFun := fun A => ⟨A.1.1, congrArg (fun V => V.1.1) A.2⟩
        invFun := fun A => ⟨⟨A.1, V.1, V.2, A.2⟩, Subtype.ext (Subtype.ext A.2)⟩
        left_inv := fun A => rfl
        right_inv := fun A => rfl }
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_schubertCell,
    smul_eq_mul, mul_comm]

/-- (1.117): `γ(n, q) = q^{C(n,2)} (q-1)^n ∑_{w ∈ S_n} q^{inv(w)}`. -/
@[enumerative_combinatorics "lem_1_10_p102_card_gl_inv"]
theorem card_GL_eq_sum_inv (n : ℕ) :
    Nat.card (GL (Fin n) F) =
      Fintype.card F ^ n.choose 2 * (Fintype.card F - 1) ^ n *
        ∑ w : Equiv.Perm (Fin n), Fintype.card F ^ numInversions ⇑w := by
  classical
  let f : GL (Fin n) F → Equiv.Perm (Fin n) := fun A =>
    (existsUnique_mem_bruhatCell A).exists.choose
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← card_bruhatCell (F := F) w]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun A => ?_)
  have hA := (existsUnique_mem_bruhatCell A).exists.choose_spec
  refine ⟨?_, (existsUnique_mem_bruhatCell A).unique hA⟩
  rintro rfl
  exact hA

omit [Fintype F] in
/-- Left multiplication by a lower triangular matrix `L` does not change the row spaces of `M`,
provided `L * M` is invertible. -/
theorem rowFlag_mul_of_lowerTriangular {L M : Matrix (Fin n) (Fin n) F}
    (hL : ∀ i j, i < j → L i j = 0) (h : IsUnit (L * M)) : rowFlag (L * M) = rowFlag M := by
  funext k
  have hrow : ∀ i, (L * M) i = ∑ j, L i j • M j := by
    intro i
    ext c
    simp [Matrix.mul_apply, Finset.sum_apply]
  have hle : rowFlag (L * M) k ≤ rowFlag M k := by
    rw [rowFlag, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe]
    rw [hrow]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : i.1 < j
    · rw [hL _ _ hj, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, ?_⟩, rfl⟩)
      have := i.2
      rw [not_lt, Fin.le_iff_val_le_val] at hj
      omega
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [finrank_rowFlag_of_isUnit h k]
  calc Module.finrank F (rowFlag M k) ≤ Fintype.card {j : Fin n // j.val < k} :=
        finrank_range_le_card _
    _ = k := Fintype.card_fin_lt_of_le (Nat.lt_succ_iff.mp k.2)

omit [Fintype F] in
/-- If `A` and `M` have the same row spaces, then `A = L * M` with `L` lower triangular. -/
theorem exists_lowerTriangular_mul_eq_of_rowFlag_eq {A M : Matrix (Fin n) (Fin n) F}
    (h : rowFlag A = rowFlag M) :
    ∃ L : Matrix (Fin n) (Fin n) F, (∀ i j, i < j → L i j = 0) ∧ A = L * M := by
  have hrow : ∀ i : Fin n, ∃ c : Fin n → F, (∀ j, i < j → c j = 0) ∧ ∑ j, c j • M j = A i := by
    intro i
    have hmem : A i ∈ rowFlag M i.succ := by
      rw [← h]
      exact row_mem_rowFlag_succ _ i
    rw [rowFlag_apply, Finsupp.mem_span_image_iff_linearCombination] at hmem
    obtain ⟨l, hl, hlA⟩ := hmem
    refine ⟨l, fun j hj => ?_, ?_⟩
    · by_contra hne
      have := hl (Finsupp.mem_support_iff.mpr hne)
      simp only [Set.mem_ofPred_eq, Fin.val_succ] at this
      rw [Fin.lt_def] at hj
      omega
    · rw [← hlA, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      simp
  obtain ⟨L, hL, hLA⟩ : ∃ L : Matrix (Fin n) (Fin n) F, (∀ i j, i < j → L i j = 0) ∧
      ∀ i, ∑ j, L i j • M j = A i :=
    ⟨fun i => (hrow i).choose, fun i => (hrow i).choose_spec.1,
      fun i => (hrow i).choose_spec.2⟩
  refine ⟨L, hL, ?_⟩
  ext i k
  rw [← hLA i, Matrix.mul_apply, Finset.sum_apply]
  simp

omit [Fintype F] in
/-- Every `A ∈ Γ_w` factors uniquely as `A = LM` with `L` lower triangular invertible and `M`
`w`-reduced, and every such product lies in `Γ_w`. -/
@[enumerative_combinatorics "lem_1_10_p102_bruhat_LM"]
theorem mem_bruhatCell_iff_existsUnique (w : Equiv.Perm (Fin n)) (A : GL (Fin n) F) :
    A ∈ bruhatCell w ↔ ∃! p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F,
      (∀ i j, i < j → p.1 i j = 0) ∧ IsUnit p.1.det ∧ IsWReduced w p.2 ∧
        (A : Matrix (Fin n) (Fin n) F) = p.1 * p.2 := by
  have hAu : IsUnit (A : Matrix (Fin n) (Fin n) F) := A.isUnit
  have hAdet : IsUnit (A : Matrix (Fin n) (Fin n) F).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hAu
  constructor
  · rintro ⟨V, ⟨M, hM, hMV⟩, hAV⟩
    obtain ⟨L, hL, hA⟩ := exists_lowerTriangular_mul_eq_of_rowFlag_eq (hAV.trans hMV.symm)
    have hdet : IsUnit (L.det * M.det) := by rwa [← Matrix.det_mul, ← hA]
    have hMdet : IsUnit M.det := isUnit_of_mul_isUnit_right hdet
    refine ⟨(L, M), ⟨hL, isUnit_of_mul_isUnit_left hdet, hM, hA⟩, ?_⟩
    rintro ⟨L', M'⟩ ⟨hL', -, hM', hA'⟩
    have h1 : rowFlag M' = V.1 := by
      rw [← hAV, hA', rowFlag_mul_of_lowerTriangular hL' (hA' ▸ hAu)]
    have hMM : (w, M') = (w, M) := (existsUnique_isWReduced_rowFlag V).unique ⟨hM', h1⟩ ⟨hM, hMV⟩
    obtain rfl : M' = M := congrArg Prod.snd hMM
    have hLL : L' = L := by
      rw [← Matrix.mul_nonsing_inv_cancel_right _ L' hMdet, ← hA', hA,
        Matrix.mul_nonsing_inv_cancel_right _ L hMdet]
    rw [hLL]
  · rintro ⟨⟨L, M⟩, ⟨hL, -, hM, hA⟩, -⟩
    refine ⟨rowCompleteFlag A, ⟨M, hM, ?_⟩, rfl⟩
    change rowFlag M = rowFlag (A : Matrix (Fin n) (Fin n) F)
    rw [hA, rowFlag_mul_of_lowerTriangular hL (hA ▸ hAu)]

end EnumerativeCombinatorics
