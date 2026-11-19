/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.JeuDeTaquin.ReadingOrder
public import EnumerativeCombinatorics.YoungTableau.RSK
public import EnumerativeCombinatorics.SymmetricFunction.DualCauchyIdentity
public import EnumerativeCombinatorics.SymmetricFunction.SumSchurFun
public import EnumerativeCombinatorics.YoungTableau.RSK.Symmetry
public import EnumerativeCombinatorics.SymmetricFunction.Schur.LittlewoodRichardsonCoeff
public import EnumerativeCombinatorics.YoungTableau.GreeneTheorem
public import EnumerativeCombinatorics.YoungTableau.LittlewoodRichardson.InverseReadingWords

/-!
# Intertwining numbers as counts of bijections

Theorem A1.3.8 of Stanley, *Enumerative Combinatorics* Vol. 2 (p. 435): for skew shapes
`θ = λ/μ` and `σ = κ/ρ`, the intertwining number `⟨s_θ, s_σ⟩` is the number of bijections
`f : θ → σ` such that `a ⪯NW b` implies `f a ⪯SW f b` and `f a ⪯NW f b` implies `a ⪯SW b`.

The proof has two steps. Number the cells of `θ` and of `σ` (`N` cells each) by their positions
`0, …, N - 1` in the reading order (rows from the bottom up, each from left to right). A bijection
`f` then becomes a permutation `u ∈ 𝔖_N`, and the filling `a ↦ (position of f a)` of `θ` has
reading word `u`, while the filling `b ↦ (position of f⁻¹ b)` of `σ` has reading word `u⁻¹`.

* Step 1: `f` satisfies (i) and (ii) if and only if both fillings are standard tableaux. The
  converse direction reduces to neighbouring cells `a`, `b`; when `b` lies directly below `a` and
  `f a` lies strictly southeast of `f b`, the cell directly below `f b` gives a configuration of
  the same kind for `f⁻¹`, and that one gives a configuration for `f` in a column strictly to the
  left of `a`, so a descent on the column excludes it.
* Step 2: the permutations `u` with `u` a reading word of a standard tableau of shape `θ` and `u⁻¹`
  one of shape `σ` are counted with the RSK correspondence: whether `u` is such a reading word
  depends only on its recording tableau, `u ↦ u⁻¹` swaps the two tableaux, and for a fixed
  insertion tableau of shape `ν` there are `c^θ_ν` of them; so there are `∑_ν c^θ_ν c^σ_ν`, which
  is `⟨s_θ, s_σ⟩` by (7.64) and the orthonormality of the Schur functions.

## Main results

* `EnumerativeCombinatorics.conditions_iff`: Step 1.
* `EnumerativeCombinatorics.card_conditions_eq`: the bijections of the theorem correspond to
  the permutations `u` with `u`, `u⁻¹` reading words of standard tableaux of shapes `θ`, `σ`.
* `EnumerativeCombinatorics.card_isReadingPerm_and_inv`: Step 2.
* `EnumerativeCombinatorics.hallInner_skewSchurFun_eq_card_equiv`: Theorem A1.3.8.

## Implementation notes

The two facts used in Step 2 about reading words of standard tableaux of a skew shape (they are
closed under equal recording tableaux, and are counted by `c^λ_{μν}` for a fixed insertion
tableau) are `EnumerativeCombinatorics.exists_readingWord_eq_oneLineWord_of_rsk_snd_eq` and
`EnumerativeCombinatorics.lrCoeff_eq_card_insertWord_readingWord`. The RSK correspondence
`EnumerativeCombinatorics.rskEquiv` between `𝔖_N` and pairs of standard Young tableaux is in
`EnumerativeCombinatorics.YoungTableau.Schensted`.

## References

* [R. Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999], Appendix 1, Theorem A1.3.8
* S. Fomin and C. Greene, *A Littlewood-Richardson miscellany* (reference [3] of Appendix 1)
-/

@[expose] public section

namespace EnumerativeCombinatorics

section


variable {lam mu kap rho : YoungDiagram}

/-! ### The reading order and reading-monotone bijections -/

/-- A bijection `f` between the cells of two skew shapes is reading-monotone if `f a` comes
before `f b` in the reading order whenever `a ≠ b` and `a` is weakly northwest of `b`: the
filling `a ↦ (position of f a in the reading order)` is a standard tableau. -/
def IsReadingMonotone (f : SkewCells lam mu ≃ SkewCells kap rho) : Prop :=
  ∀ a b : SkewCells lam mu, a ≠ b → IsWeaklyNW a.1 b.1 → ReadsBefore (f a).1 (f b).1

/-- A box lies in `λ/μ` if and only if it lies in `λ` and not in `μ`. -/
theorem mem_skewCells_iff {c : ℕ × ℕ} : c ∈ lam.cells \ mu.cells ↔ c ∈ lam ∧ c ∉ mu := by
  simp

/-- A box between two boxes of a skew shape lies in the skew shape. -/
theorem mem_of_between {a b c : ℕ × ℕ} (ha : a ∈ lam.cells \ mu.cells)
    (hb : b ∈ lam.cells \ mu.cells) (h₁ : a.1 ≤ c.1) (h₂ : a.2 ≤ c.2) (h₃ : c.1 ≤ b.1)
    (h₄ : c.2 ≤ b.2) : c ∈ lam.cells \ mu.cells := by
  rw [mem_skewCells_iff] at *
  exact ⟨lam.up_left_mem h₃ h₄ hb.1, fun hc => ha.2 (mu.up_left_mem h₁ h₂ hc)⟩

/-- If `x ≠ y` and `x` is weakly southwest of `y`, then `x` comes before `y` in the reading
order. -/
theorem readsBefore_of_isWeaklySW {x y : ℕ × ℕ} (h : IsWeaklySW x y) (hne : x ≠ y) :
    ReadsBefore x y := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp only [IsWeaklySW, ReadsBefore, ne_eq, Prod.mk.injEq] at *
  omega

/-- The relation `⪯SW` is transitive. -/
theorem IsWeaklySW.trans {x y z : ℕ × ℕ} (h : IsWeaklySW x y) (h' : IsWeaklySW y z) :
    IsWeaklySW x z :=
  ⟨h'.1.trans h.1, h.2.trans h'.2⟩

section Core

variable {f : SkewCells lam mu ≃ SkewCells kap rho}

/-- The step of the descent: if `a` lies directly above `b` but `f a` lies strictly below and
strictly to the right of `f b`, then the box `s` directly below `f b` lies in `σ`, and `f⁻¹ s`
lies strictly above and strictly to the left of `b = f⁻¹ (f b)`. -/
theorem exists_symm_lt_and_lt_of_below (hf : IsReadingMonotone f) (hf' : IsReadingMonotone f.symm)
    (a b : SkewCells lam mu) (hab : b.1 = (a.1.1 + 1, a.1.2)) (h₁ : (f b).1.1 < (f a).1.1)
    (h₂ : (f b).1.2 < (f a).1.2) :
    ∃ s : SkewCells kap rho, s.1 = ((f b).1.1 + 1, (f b).1.2) ∧
      (f.symm s).1.1 < b.1.1 ∧ (f.symm s).1.2 < b.1.2 := by
  have hs : ((f b).1.1 + 1, (f b).1.2) ∈ kap.cells \ rho.cells :=
    mem_of_between (f b).2 (f a).2 (by simp) le_rfl (by simpa using h₁) h₂.le
  set s : SkewCells kap rho := ⟨_, hs⟩ with hs_def
  refine ⟨s, rfl, ?_⟩
  have hqs := hf' (f b) s (fun h => by simpa [s] using congrArg (fun x => x.1.1) h)
    ⟨by simp [s], by simp [s]⟩
  have hsp := hf' s (f a) (fun h => by
      have := congrArg (fun x => x.1.2) h
      simp only [s] at this
      omega)
    ⟨by simpa [s] using h₁, by simpa [s] using h₂.le⟩
  simp only [Equiv.symm_apply_apply] at hqs hsp
  set x := f.symm s with hx
  obtain ⟨a₁, a₂⟩ := a.1
  rw [hab] at hqs ⊢
  simp only [ReadsBefore] at hqs hsp ⊢
  rcases hqs with hqs | ⟨hqs₁, hqs₂⟩
  · omega
  · exfalso
    have hbx : b ≠ x := fun h => by rw [← h, hab] at hqs₂; simp at hqs₂
    have := hf b x hbx ⟨by rw [hab]; omega, by rw [hab]; omega⟩
    rw [hx, Equiv.apply_symm_apply] at this
    simp only [ReadsBefore, s] at this
    omega

/-- There is no box `a` directly above a box `b` with `f a` strictly below and strictly to the
right of `f b`: a descent on the column of `a`, alternating between `f` and `f⁻¹`. -/
theorem not_lt_and_lt_of_below (hf : IsReadingMonotone f) (hf' : IsReadingMonotone f.symm)
    (a b : SkewCells lam mu) (hab : b.1 = (a.1.1 + 1, a.1.2)) :
    ¬ ((f b).1.1 < (f a).1.1 ∧ (f b).1.2 < (f a).1.2) := by
  revert a b
  intro a
  induction h : a.1.2 using Nat.strong_induction_on generalizing a with
  | _ c ih =>
  intro b hab ⟨h₁, h₂⟩
  obtain ⟨s, hs, hs₁, hs₂⟩ := exists_symm_lt_and_lt_of_below hf hf' a b (by rw [hab, h]) h₁ h₂
  obtain ⟨t, ht, ht₁, ht₂⟩ := exists_symm_lt_and_lt_of_below (f := f.symm) hf'
    (by simpa using hf) (f b) s (by simpa using hs) (by simpa using hs₁) (by simpa using hs₂)
  simp only [Equiv.symm_symm] at ht₁ ht₂
  refine ih _ ?_ (f.symm s) rfl t ht ⟨?_, ?_⟩
  · have := congrArg Prod.snd hab
    simp only at this
    omega
  · simpa [hs] using ht₁
  · simpa [hs] using ht₂

/-- If `f` and `f⁻¹` are reading-monotone and `b` lies directly to the right of `a`, then
`f a ⪯SW f b`. -/
theorem isWeaklySW_of_right (hf : IsReadingMonotone f) (hf' : IsReadingMonotone f.symm)
    (a b : SkewCells lam mu) (hab : b.1 = (a.1.1, a.1.2 + 1)) :
    IsWeaklySW (f a).1 (f b).1 := by
  have hne : a ≠ b := fun h => by rw [h] at hab; simpa using congrArg Prod.snd hab
  have h := hf a b hne ⟨by rw [hab], by rw [hab]; omega⟩
  by_contra hsw
  have hba : f b ≠ f a := fun h' => hne (f.injective h'.symm)
  have h' := hf' (f b) (f a) hba
  simp only [Equiv.symm_apply_apply] at h'
  simp only [ReadsBefore, IsWeaklySW, IsWeaklyNW, hab] at h h' hsw
  omega

/-- If `f` and `f⁻¹` are reading-monotone and `b` lies directly below `a`, then
`f a ⪯SW f b`. -/
theorem isWeaklySW_of_below (hf : IsReadingMonotone f) (hf' : IsReadingMonotone f.symm)
    (a b : SkewCells lam mu) (hab : b.1 = (a.1.1 + 1, a.1.2)) :
    IsWeaklySW (f a).1 (f b).1 := by
  have hne : a ≠ b := fun h => by rw [h] at hab; simpa using congrArg Prod.fst hab
  have h := hf a b hne ⟨by rw [hab]; omega, by rw [hab]⟩
  have hnb := not_lt_and_lt_of_below hf hf' a b hab
  simp only [ReadsBefore, IsWeaklySW] at h hnb ⊢
  omega

/-- If both `f` and `f⁻¹` are reading-monotone, then `a ⪯NW b` implies `f a ⪯SW f b`. -/
theorem isWeaklySW_of_isWeaklyNW (hf : IsReadingMonotone f) (hf' : IsReadingMonotone f.symm)
    (a b : SkewCells lam mu) (h : IsWeaklyNW a.1 b.1) : IsWeaklySW (f a).1 (f b).1 := by
  induction hn : (b.1.1 - a.1.1) + (b.1.2 - a.1.2) generalizing a with
  | zero =>
    have : a = b := Subtype.ext (Prod.ext (by have := h.1; omega) (by have := h.2; omega))
    subst this
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := h
    rcases h₂.lt_or_eq with h₂ | h₂
    · let a' : SkewCells lam mu := ⟨(a.1.1, a.1.2 + 1),
        mem_of_between a.2 b.2 le_rfl (by simp) h₁ (by simpa using h₂)⟩
      exact IsWeaklySW.trans (isWeaklySW_of_right hf hf' a a' rfl)
        (ih a' ⟨h₁, by simpa [a'] using h₂⟩ (by simp only [a']; omega))
    · have h₁ : a.1.1 < b.1.1 := by omega
      let a' : SkewCells lam mu := ⟨(a.1.1 + 1, a.1.2),
        mem_of_between a.2 b.2 (by simp) le_rfl (by simpa using h₁) h₂.le⟩
      exact IsWeaklySW.trans (isWeaklySW_of_below hf hf' a a' rfl)
        (ih a' ⟨by simpa [a'] using h₁, by simp [a', h₂]⟩ (by simp only [a']; omega))

/-- Step 1 of the proof of Theorem A1.3.8: `f` satisfies conditions (i) and (ii) if and only if
`f` and `f⁻¹` are reading-monotone. -/
theorem conditions_iff (f : SkewCells lam mu ≃ SkewCells kap rho) :
    (∀ a b, (IsWeaklyNW a.1 b.1 → IsWeaklySW (f a).1 (f b).1) ∧
        (IsWeaklyNW (f a).1 (f b).1 → IsWeaklySW a.1 b.1)) ↔
      IsReadingMonotone f ∧ IsReadingMonotone f.symm := by
  constructor
  · intro h
    refine ⟨fun a b hne hab => readsBefore_of_isWeaklySW ((h a b).1 hab)
      fun h' => hne (f.injective (Subtype.ext h')), fun a b hne hab => ?_⟩
    exact readsBefore_of_isWeaklySW ((h (f.symm a) (f.symm b)).2 (by simpa using hab))
      fun h' => hne (f.symm.injective (Subtype.ext h'))
  · rintro ⟨hf, hf'⟩ a b
    refine ⟨isWeaklySW_of_isWeaklyNW hf hf' a b, fun hab => ?_⟩
    simpa using isWeaklySW_of_isWeaklyNW (f := f.symm) hf' (by simpa using hf) (f a) (f b) hab

end Core

/-! ### The reading order of a skew shape -/

variable (lam mu) in
/-- The position of a cell of `λ/μ` in the reading order, as an element of `Fin N`,
`N = |λ/μ|`. -/
def readingEquiv {N : ℕ} (hN : (lam.cells \ mu.cells).card = N) : SkewCells lam mu ≃ Fin N :=
  (((nodup_cellsInReadingOrder _).getEquiv _).trans
    (Equiv.subtypeEquivRight fun _ => mem_cellsInReadingOrder)).symm.trans
    (finCongr ((length_cellsInReadingOrder _).trans hN))

/-- The cell of `λ/μ` at position `i` in the reading order is the `i`-th entry of
`cellsInReadingOrder`. -/
theorem readingEquiv_symm_apply {N : ℕ} (hN : (lam.cells \ mu.cells).card = N) (i : Fin N) :
    ((readingEquiv lam mu hN).symm i).1 =
      (cellsInReadingOrder (lam.cells \ mu.cells))[(i : ℕ)]'(by
        rw [length_cellsInReadingOrder, hN]; exact i.2) :=
  rfl

/-- The position of `x` in the reading order is less than that of `y` if and only if `x` comes
before `y` in the reading order. -/
theorem readingEquiv_lt_iff {N : ℕ} (hN : (lam.cells \ mu.cells).card = N)
    (x y : SkewCells lam mu) :
    readingEquiv lam mu hN x < readingEquiv lam mu hN y ↔ ReadsBefore x.1 y.1 := by
  set e := readingEquiv lam mu hN
  have key : ∀ i j : Fin N, i < j → ReadsBefore (e.symm i).1 (e.symm j).1 := by
    intro i j hij
    rw [readingEquiv_symm_apply, readingEquiv_symm_apply]
    exact List.pairwise_iff_getElem.mp (pairwise_cellsInReadingOrder _) _ _ _ _ hij
  rcases lt_trichotomy (e x) (e y) with h | h | h
  · simpa [h] using key _ _ h
  · rw [e.injective h]
    simp [ReadsBefore.irrefl]
  · have := key _ _ h
    simp only [Equiv.symm_apply_apply] at this
    exact iff_of_false (not_lt.mpr h.le) this.asymm

/-- The reading word of a semistandard tableau `T` of shape `λ/μ` lists the entries of `T` at
the cells of `λ/μ` in the reading order. -/
theorem readingWord_ofSkewSSYT_eq_ofFn {N : ℕ} (hN : (lam.cells \ mu.cells).card = N)
    (T : SkewSemistandardYoungTableau lam mu) :
    (SkewFilling.ofSkewSSYT T).readingWord =
      List.ofFn fun i => T ((readingEquiv lam mu hN).symm i).1.1
        ((readingEquiv lam mu hN).symm i).1.2 := by
  rw [readingWord_eq_map]
  have hc : (SkewFilling.ofSkewSSYT T).cells = lam.cells \ mu.cells := rfl
  rw [hc]
  refine List.ext_getElem (by simp [length_cellsInReadingOrder, hN]) fun n h₁ h₂ => ?_
  have hmem := mem_cellsInReadingOrder.mp
    (List.getElem_mem (l := cellsInReadingOrder (lam.cells \ mu.cells)) (by simpa using h₁))
  rw [List.getElem_map, List.getElem_ofFn, readingEquiv_symm_apply]
  exact if_pos hmem

/-! ### Reading words of standard tableaux as permutations -/

/-- The entries of a semistandard tableau weakly increase along `⪯NW`. -/
theorem le_of_isWeaklyNW (T : SkewSemistandardYoungTableau lam mu) {a b : ℕ × ℕ}
    (ha : a ∈ lam.cells \ mu.cells) (hb : b ∈ lam.cells \ mu.cells) (h : IsWeaklyNW a b) :
    T a.1 a.2 ≤ T b.1 b.2 := by
  have hc := mem_skewCells_iff.mp (mem_of_between (c := (a.1, b.2)) ha hb le_rfl h.2 h.1 le_rfl)
  have ha' := mem_skewCells_iff.mp ha
  have hb' := mem_skewCells_iff.mp hb
  calc T a.1 a.2 ≤ T a.1 b.2 := by
        rcases h.2.lt_or_eq with h₂ | h₂
        · exact T.row_weak' h₂ hc.1 ha'.2
        · rw [h₂]
    _ ≤ T b.1 b.2 := by
        rcases h.1.lt_or_eq with h₁ | h₁
        · exact (T.col_strict' h₁ hb'.1 hc.2).le
        · rw [h₁]

variable (lam mu) in
/-- The permutation `u ∈ 𝔖_N` is the reading word of a standard tableau of shape `λ/μ`. -/
def IsReadingPerm {N : ℕ} (u : Equiv.Perm (Fin N)) : Prop :=
  ∃ T : SkewStandardYoungTableau lam mu,
    (SkewFilling.ofSkewSSYT T.1).readingWord = oneLineWord u

/-- The reading word of a standard tableau `T` is the one-line word of `u` exactly when `T` puts
`u i` in the `i`-th cell of the reading order. -/
theorem readingWord_eq_oneLineWord_iff {N : ℕ} (hN : (lam.cells \ mu.cells).card = N)
    (T : SkewSemistandardYoungTableau lam mu) (u : Equiv.Perm (Fin N)) :
    (SkewFilling.ofSkewSSYT T).readingWord = oneLineWord u ↔
      ∀ c : SkewCells lam mu, T c.1.1 c.1.2 = u (readingEquiv lam mu hN c) := by
  rw [readingWord_ofSkewSSYT_eq_ofFn hN, oneLineWord]
  constructor
  · intro h c
    simpa using congrFun (List.ofFn_injective h) (readingEquiv lam mu hN c)
  · intro h
    congr 1
    funext i
    simpa using h ((readingEquiv lam mu hN).symm i)

/-- The filling of `λ/μ` putting `u i` in the `i`-th cell of the reading order, a semistandard
tableau when it increases along `⪯NW`. -/
def ofReadingPerm (hle : mu ≤ lam) {N : ℕ} (hN : (lam.cells \ mu.cells).card = N)
    (u : Equiv.Perm (Fin N)) (h : ∀ a b : SkewCells lam mu, a ≠ b → IsWeaklyNW a.1 b.1 →
      u (readingEquiv lam mu hN a) < u (readingEquiv lam mu hN b)) :
    SkewSemistandardYoungTableau lam mu where
  inner_le := hle
  entry i j :=
    if hc : (i, j) ∈ lam.cells \ mu.cells then u (readingEquiv lam mu hN ⟨(i, j), hc⟩) else 0
  row_weak' := by
    intro i j₁ j₂ hj h₂ h₁
    have hc₁ : (i, j₁) ∈ lam.cells \ mu.cells :=
      mem_skewCells_iff.mpr ⟨lam.up_left_mem le_rfl hj.le h₂, h₁⟩
    have hc₂ : (i, j₂) ∈ lam.cells \ mu.cells :=
      mem_skewCells_iff.mpr ⟨h₂, fun h => h₁ (mu.up_left_mem le_rfl hj.le h)⟩
    rw [dif_pos hc₁, dif_pos hc₂]
    exact (h ⟨_, hc₁⟩ ⟨_, hc₂⟩ (fun h => by simp at h; omega) ⟨le_rfl, hj.le⟩).le
  col_strict' := by
    intro i₁ i₂ j hi h₂ h₁
    have hc₁ : (i₁, j) ∈ lam.cells \ mu.cells :=
      mem_skewCells_iff.mpr ⟨lam.up_left_mem hi.le le_rfl h₂, h₁⟩
    have hc₂ : (i₂, j) ∈ lam.cells \ mu.cells :=
      mem_skewCells_iff.mpr ⟨h₂, fun h => h₁ (mu.up_left_mem hi.le le_rfl h)⟩
    rw [dif_pos hc₁, dif_pos hc₂]
    exact h ⟨_, hc₁⟩ ⟨_, hc₂⟩ (fun h => by simp at h; omega) ⟨hi.le, le_rfl⟩
  zeros' := by
    intro i j hij
    rw [dif_neg]
    rw [mem_skewCells_iff]
    tauto

/-- `ofReadingPerm` puts `u i` in the `i`-th cell of the reading order. -/
theorem ofReadingPerm_apply (hle : mu ≤ lam) {N : ℕ} (hN : (lam.cells \ mu.cells).card = N)
    (u : Equiv.Perm (Fin N)) (h : ∀ a b : SkewCells lam mu, a ≠ b → IsWeaklyNW a.1 b.1 →
      u (readingEquiv lam mu hN a) < u (readingEquiv lam mu hN b)) (c : SkewCells lam mu) :
    ofReadingPerm hle hN u h c.1.1 c.1.2 = u (readingEquiv lam mu hN c) := by
  change dite _ _ _ = _
  rw [dif_pos c.2]

/-- `ofReadingPerm` is a standard tableau. -/
theorem isSkewStandardTableau_ofReadingPerm (hle : mu ≤ lam) {N : ℕ}
    (hN : (lam.cells \ mu.cells).card = N) (u : Equiv.Perm (Fin N))
    (h : ∀ a b : SkewCells lam mu, a ≠ b → IsWeaklyNW a.1 b.1 →
      u (readingEquiv lam mu hN a) < u (readingEquiv lam mu hN b)) :
    IsSkewStandardTableau (ofReadingPerm hle hN u h) := by
  have hT := ofReadingPerm_apply hle hN u h
  set e := readingEquiv lam mu hN
  intro k
  rw [onesExp_apply, SkewSemistandardYoungTableau.content, hN]
  split_ifs with hk
  · rw [Finset.card_eq_one]
    refine ⟨(e.symm (u.symm ⟨k, hk⟩)).1, ?_⟩
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, hck⟩
      rw [hT ⟨c, hc⟩] at hck
      have : u (e ⟨c, hc⟩) = ⟨k, hk⟩ := Fin.ext hck
      rw [← this]
      simp
    · rintro rfl
      refine ⟨(e.symm (u.symm ⟨k, hk⟩)).2, ?_⟩
      rw [hT]
      simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc hck
    rw [hT ⟨c, hc⟩] at hck
    exact hk (hck ▸ (u (e ⟨c, hc⟩)).2)

/-- A permutation `u ∈ 𝔖_N`, `N = |λ/μ|`, is the reading word of a standard tableau of shape
`λ/μ` if and only if the filling putting `u i` in the `i`-th cell of the reading order increases
along `⪯NW`. -/
theorem isReadingPerm_iff (hle : mu ≤ lam) {N : ℕ} (hN : (lam.cells \ mu.cells).card = N)
    (u : Equiv.Perm (Fin N)) :
    IsReadingPerm lam mu u ↔ ∀ a b : SkewCells lam mu, a ≠ b → IsWeaklyNW a.1 b.1 →
      u (readingEquiv lam mu hN a) < u (readingEquiv lam mu hN b) := by
  refine ⟨fun ⟨T, hT⟩ a b hne hab => ?_, fun h =>
    ⟨⟨_, isSkewStandardTableau_ofReadingPerm hle hN u h⟩,
      (readingWord_eq_oneLineWord_iff hN _ u).mpr (ofReadingPerm_apply hle hN u h)⟩⟩
  rw [readingWord_eq_oneLineWord_iff hN] at hT
  have hTle := le_of_isWeaklyNW T.1 a.2 b.2 hab
  rw [hT, hT] at hTle
  exact lt_of_le_of_ne hTle fun h => hne ((readingEquiv lam mu hN).injective (u.injective h))

/-- Step 1 of the proof of Theorem A1.3.8: the bijections `f : θ → σ` satisfying (i) and (ii)
correspond, through the positions in the reading orders, to the permutations `u ∈ 𝔖_N` that
are reading words of standard tableaux of shape `θ` whose inverses are reading words of standard
tableaux of shape `σ`. -/
theorem card_conditions_eq (h₁ : mu ≤ lam) (h₂ : rho ≤ kap) {N : ℕ}
    (hθ : (lam.cells \ mu.cells).card = N) (hσ : (kap.cells \ rho.cells).card = N) :
    Nat.card {f : SkewCells lam mu ≃ SkewCells kap rho //
        ∀ a b, (IsWeaklyNW a.1 b.1 → IsWeaklySW (f a).1 (f b).1) ∧
          (IsWeaklyNW (f a).1 (f b).1 → IsWeaklySW a.1 b.1)} =
      Nat.card {u : Equiv.Perm (Fin N) // IsReadingPerm lam mu u ∧ IsReadingPerm kap rho u⁻¹} := by
  set eθ := readingEquiv lam mu hθ
  set eσ := readingEquiv kap rho hσ
  refine Nat.card_congr (Equiv.subtypeEquiv (eθ.equivCongr eσ) fun f => ?_)
  have hsymm : ∀ x, ((eθ.equivCongr eσ) f).symm (eσ x) = eθ (f.symm x) := fun x => by
    simp [Equiv.equivCongr]
  rw [conditions_iff, isReadingPerm_iff h₁ hθ, isReadingPerm_iff h₂ hσ, Equiv.Perm.inv_def]
  simp only [Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply, hsymm, eθ, eσ,
    readingEquiv_lt_iff, IsReadingMonotone]

/-! ### Standard tableaux and their reading words -/

/-- The reading word of a standard tableau of shape `λ/μ`, `|λ/μ| = N`, is the one-line word of a
permutation `u ∈ 𝔖_N`. -/
theorem exists_readingWord_eq_oneLineWord {N : ℕ} (hN : (lam.cells \ mu.cells).card = N)
    (T : SkewStandardYoungTableau lam mu) :
    ∃ u : Equiv.Perm (Fin N), (SkewFilling.ofSkewSSYT T.1).readingWord = oneLineWord u := by
  set e := readingEquiv lam mu hN
  let g : SkewCells lam mu → Fin N := fun c => ⟨_, hN ▸ T.entry_lt c.2⟩
  have hg : Function.Injective g := fun a b hab =>
    Subtype.ext (eq_of_entry_eq T a.2 b.2 (congrArg Fin.val hab))
  have hgb : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hg, ?_⟩
    rw [Fintype.card_fin, ← hN, Fintype.card_coe]
  refine ⟨e.symm.trans (Equiv.ofBijective g hgb), ?_⟩
  rw [readingWord_eq_oneLineWord_iff hN]
  intro c
  simp [g, e]

/-- A standard tableau of shape `λ/μ` is determined by its reading word. -/
theorem eq_of_readingWord_eq {T T' : SkewStandardYoungTableau lam mu}
    (h : (SkewFilling.ofSkewSSYT T.1).readingWord = (SkewFilling.ofSkewSSYT T'.1).readingWord) :
    T = T' := by
  rw [readingWord_ofSkewSSYT_eq_ofFn rfl, readingWord_ofSkewSSYT_eq_ofFn rfl] at h
  have h' := List.ofFn_injective h
  refine Subtype.ext (DFunLike.ext _ _ fun i => funext fun j => ?_)
  by_cases hc : (i, j) ∈ lam.cells \ mu.cells
  · simpa using congrFun h' (readingEquiv lam mu rfl ⟨(i, j), hc⟩)
  · rw [mem_skewCells_iff, not_and_or, not_not] at hc
    exact (T.1.zeros' hc).trans (T'.1.zeros' hc).symm

/-- The standard tableaux of shape `λ/μ`, `|λ/μ| = N`, correspond to the permutations of `𝔖_N`
that are their reading words. -/
noncomputable def skewSYTEquiv {N : ℕ} (hN : (lam.cells \ mu.cells).card = N) :
    SkewStandardYoungTableau lam mu ≃ {u : Equiv.Perm (Fin N) // IsReadingPerm lam mu u} :=
  Equiv.ofBijective
    (fun T => ⟨(exists_readingWord_eq_oneLineWord hN T).choose,
      T, (exists_readingWord_eq_oneLineWord hN T).choose_spec⟩)
    ⟨fun T T' h => eq_of_readingWord_eq <| by
        rw [(exists_readingWord_eq_oneLineWord hN T).choose_spec,
          (exists_readingWord_eq_oneLineWord hN T').choose_spec]
        exact congrArg (fun u => oneLineWord u.1) h,
      fun ⟨u, T, hT⟩ => ⟨T, Subtype.ext <| oneLineWord_injective <| by
        rw [← (exists_readingWord_eq_oneLineWord hN T).choose_spec, hT]⟩⟩

/-- The reading word of a standard tableau `T` is the one-line word of the permutation
`skewSYTEquiv hN T`. -/
theorem readingWord_skewSYTEquiv {N : ℕ} (hN : (lam.cells \ mu.cells).card = N)
    (T : SkewStandardYoungTableau lam mu) :
    (SkewFilling.ofSkewSSYT T.1).readingWord = oneLineWord (skewSYTEquiv hN T).1 :=
  (exists_readingWord_eq_oneLineWord hN T).choose_spec

/-! ### The RSK correspondence for permutations -/

/-- The inverse of the permutation with RSK tableaux `(P, Q)` is the permutation with RSK
tableaux `(Q, P)`. -/
theorem rskInv_inv {N : ℕ} (nu : N.Partition) (P Q : StandardYoungTableau (youngDiagramOf nu)) :
    (rskInv ⟨nu, P, Q⟩)⁻¹ = rskInv ⟨nu, Q, P⟩ :=
  (existsUnique_rsk_eq ⟨nu, Q, P⟩).unique (by rw [rsk_permNatMatrix_inv, rsk_rskInv]; rfl)
    (rsk_rskInv _)

/-! ### Step 2: counting the permutations -/

section Count

/-- Whether `w ∈ 𝔖_N` is the reading word of a standard tableau of shape `λ/μ` depends only on
its recording tableau. -/
theorem isReadingPerm_rskInv_iff {N : ℕ} (nu : N.Partition)
    (P P' Q : StandardYoungTableau (youngDiagramOf nu)) :
    IsReadingPerm lam mu (rskInv ⟨nu, P, Q⟩) ↔ IsReadingPerm lam mu (rskInv ⟨nu, P', Q⟩) := by
  have h : (rsk (permNatMatrix (rskInv ⟨nu, P, Q⟩))).2 =
      (rsk (permNatMatrix (rskInv ⟨nu, P', Q⟩))).2 := by
    rw [rsk_rskInv, rsk_rskInv]
  exact ⟨exists_readingWord_eq_oneLineWord_of_rsk_snd_eq h,
    exists_readingWord_eq_oneLineWord_of_rsk_snd_eq h.symm⟩

/-- For a standard tableau `U` of shape `ν ⊢ N`, the recording tableaux `Q` such that the
permutation with tableaux `(U, Q)` is the reading word of a standard tableau of shape `λ/μ` are
`c^λ_{μν}` in number. -/
theorem card_isReadingPerm_rskInv {N : ℕ} (hN : (lam.cells \ mu.cells).card = N)
    (nu : N.Partition) (U : StandardYoungTableau (youngDiagramOf nu)) :
    (Nat.card {Q // IsReadingPerm lam mu (rskInv ⟨nu, U, Q⟩)} : ℚ) =
      lrCoeff lam mu (youngDiagramOf nu) := by
  rw [lrCoeff_eq_card_insertWord_readingWord U]
  congr 1
  let E : {T : SkewStandardYoungTableau lam mu //
        insertWord (SkewFilling.ofSkewSSYT T.1).readingWord = ssytRows U.1} ≃
      {u : {u : Equiv.Perm (Fin N) // IsReadingPerm lam mu u} //
        (rsk (permNatMatrix u.1)).1 = ssytRows U.1} :=
    (skewSYTEquiv hN).subtypeEquiv fun T => by
      rw [readingWord_skewSYTEquiv hN, rsk_permNatMatrix_fst]; rfl
  rw [Nat.card_congr E]
  refine Nat.card_eq_of_bijective (fun Q => ⟨⟨_, Q.2⟩, by rw [rsk_rskInv]⟩) ⟨?_, ?_⟩
  · intro Q Q' h
    have h' := rskInv_injective (congrArg (fun u => u.1.1) h)
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h'
    exact Subtype.ext h'
  · rintro ⟨⟨u, hu⟩, hA⟩
    obtain ⟨⟨nu', P, Q⟩, rfl⟩ := rskInv_surjective u
    rw [rsk_rskInv] at hA
    obtain ⟨rfl, hP⟩ := eq_and_heq_of_ssytRows_eq hA
    cases eq_of_heq hP
    exact ⟨⟨Q, hu⟩, rfl⟩

/-- A subtype of a sigma type is equivalent to the sigma type of the fibrewise subtypes. -/
def subtypeSigmaEquivSigmaSubtype {α : Type*} {β : α → Type*} (p : (Σ a, β a) → Prop) :
    {x : Σ a, β a // p x} ≃ Σ a, {b : β a // p ⟨a, b⟩} where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step 2 of the proof of Theorem A1.3.8: the permutations `u ∈ 𝔖_N` that are reading words of
standard tableaux of shape `θ` with `u⁻¹` a reading word of a standard tableau of shape `σ` are
`∑_{ν ⊢ N} c^θ_ν c^σ_ν` in number. -/
theorem card_isReadingPerm_and_inv {N : ℕ} (hθ : (lam.cells \ mu.cells).card = N)
    (hσ : (kap.cells \ rho.cells).card = N) :
    (Nat.card {u : Equiv.Perm (Fin N) // IsReadingPerm lam mu u ∧ IsReadingPerm kap rho u⁻¹} :
        ℚ) =
      ∑ nu : N.Partition,
        lrCoeff lam mu (youngDiagramOf nu) * lrCoeff kap rho (youngDiagramOf nu) := by
  rw [← Nat.card_congr ((rskEquiv N).subtypeEquiv fun _ => Iff.rfl),
    Nat.card_congr (subtypeSigmaEquivSigmaSubtype _), Nat.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun nu _ => ?_
  let U : StandardYoungTableau (youngDiagramOf nu) :=
    ⟨rowReadingTableau _, isStandardTableau_rowReadingTableau _⟩
  have e : {pq : StandardYoungTableau (youngDiagramOf nu) ×
        StandardYoungTableau (youngDiagramOf nu) //
        IsReadingPerm lam mu (rskInv ⟨nu, pq⟩) ∧ IsReadingPerm kap rho (rskInv ⟨nu, pq⟩)⁻¹} ≃
      {Q // IsReadingPerm lam mu (rskInv ⟨nu, U, Q⟩)} ×
        {P // IsReadingPerm kap rho (rskInv ⟨nu, U, P⟩)} :=
    (Equiv.subtypeEquivRight fun pq => by
      rw [rskInv_inv,
        isReadingPerm_rskInv_iff nu pq.1 U, isReadingPerm_rskInv_iff nu pq.2 U,
        and_comm]).trans
      ((Equiv.prodComm _ _).subtypeEquiv (p := fun pq => IsReadingPerm kap rho
          (rskInv ⟨nu, U, pq.1⟩) ∧ IsReadingPerm lam mu (rskInv ⟨nu, U, pq.2⟩))
        (fun _ => and_comm) |>.trans Equiv.subtypeProdEquivProd)
  simp only [rskEquiv_apply]
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul,
    card_isReadingPerm_rskInv hθ, card_isReadingPerm_rskInv hσ]

/-- The intertwining number `⟨s_θ, s_σ⟩ = ∑_{ν ⊢ |θ|} c^θ_ν c^σ_ν`, by (7.64) and the
orthonormality of the Schur functions. -/
theorem hallInner_skewSchurFun_eq_sum (lam mu kap rho : YoungDiagram) :
    hallInner ℚ (skewSchurFun ℚ lam mu) (skewSchurFun ℚ kap rho) =
      ∑ nu : (lam.cells.card - mu.cells.card).Partition,
        lrCoeff lam mu (youngDiagramOf nu) * lrCoeff kap rho (youngDiagramOf nu) := by
  conv_lhs => rw [skewSchurFun_eq_sum_lrCoeff_smul' lam mu]
  rw [hallInner_sum_smul_left_of_mem ℚ _ _ (fun _ => schurFun_mem _)
    (skewSchurFun_mem _ _)]
  refine Finset.sum_congr rfl fun nu _ => ?_
  rw [hallInner_comm ℚ (schurFun_mem _) (skewSchurFun_mem _ _),
    (lrCoeff_eq_hallInner_skewSchurFun kap rho _).2]

/-- Theorem A1.3.8 (p. 435): for skew shapes `θ = λ/μ` and `σ = κ/ρ`, the intertwining number
`⟨s_θ, s_σ⟩` is the number of bijections `f : θ → σ` such that (i) if `a` is weakly northwest of
`b`, then `f(a)` is weakly southwest of `f(b)`, and (ii) if `f(a)` is weakly northwest of `f(b)`,
then `a` is weakly southwest of `b`. The book states it without proof (Fomin-Greene, a version of a
result of Zelevinsky). Cells are `0`-indexed. The hypotheses `μ ⊆ λ`, `ρ ⊆ κ` make `θ` and `σ`
skew shapes: `s_{λ/μ} = 0` when `μ ⊄ λ`, while the set `λ \ μ` of cells need not be empty. -/
@[enumerative_combinatorics "thm_7A1_3_8"]
theorem hallInner_skewSchurFun_eq_card_equiv (h₁ : mu ≤ lam) (h₂ : rho ≤ kap) :
    hallInner ℚ (skewSchurFun ℚ lam mu) (skewSchurFun ℚ kap rho) =
      Nat.card {f : SkewCells lam mu ≃ SkewCells kap rho //
        ∀ a b, (IsWeaklyNW a.1 b.1 → IsWeaklySW (f a).1 (f b).1) ∧
          (IsWeaklyNW (f a).1 (f b).1 → IsWeaklySW a.1 b.1)} := by
  have hθ : (lam.cells \ mu.cells).card = lam.cells.card - mu.cells.card :=
    Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h₁)
  by_cases hN : (lam.cells \ mu.cells).card = (kap.cells \ rho.cells).card
  · rw [hallInner_skewSchurFun_eq_sum, card_conditions_eq h₁ h₂ hθ (hN.symm.trans hθ),
      card_isReadingPerm_and_inv hθ (hN.symm.trans hθ)]
  · rw [hallInner_eq_zero_of_ne ℚ (skewSchurFun_mem_symmetricFunctionsDeg ℚ h₁)
      (skewSchurFun_mem_symmetricFunctionsDeg ℚ h₂) hN]
    have : IsEmpty (SkewCells lam mu ≃ SkewCells kap rho) :=
      ⟨fun f => hN (by simpa using Fintype.card_congr f)⟩
    simp

end Count

end

end EnumerativeCombinatorics
