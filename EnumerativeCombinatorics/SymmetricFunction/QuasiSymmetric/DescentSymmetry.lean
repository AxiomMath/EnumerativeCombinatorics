/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PPartition.SkewSchurFundamental
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Basic

/-!
# Symmetry of the descent statistics of skew standard tableaux

Section 7.19 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 362-364.
Let `N = |λ/μ|`. For a weakly increasing `f : [N] → ℕ`, the coefficient of `x^f` in
`s_{λ/μ} = ∑_T L_{co(T)}` (Theorem 7.19.7) is the number of standard tableaux `T` of shape `λ/μ`
such that `f` increases strictly across every descent of `T`. Since `s_{λ/μ}` is symmetric
(Theorem 7.10.2), this number does not change when the values of `f` are permuted. Two choices
of `f` give:

* Proposition 7.19.9: the number of `T` with `i ∈ D(T)` does not depend on `i`;
* the step `c_α = c_{α*}` of the proof of Proposition 7.19.11: `D(T) = S` and `D(T) = N - S`
  are equally frequent.

## Main results

* `EnumerativeCombinatorics.coeff_funContent_skewSchurFun`: the coefficient of `x^f` in
  `s_{λ/μ}`, `f` weakly increasing.
* `EnumerativeCombinatorics.card_filter_not_mem_skewSytDescentSet_eq`: as many `T` have
  `i ∉ D(T)` as have `i + 1 ∉ D(T)`, the step of Proposition 7.19.9.
* `EnumerativeCombinatorics.card_filter_skewSytDescentSet_eq_image_tsub`: `D(T) = S` and
  `D(T) = N - S` are equally frequent.

## Implementation notes

Instead of the `M`-expansion of `s_{λ/μ}` and Proposition 7.19.2, the proofs read off single
coefficients of `s_{λ/μ}`: for `f` weakly increasing, `x^f` occurs in `L_α` with coefficient `1`
if `f` increases strictly at every element of `S_α`, and `0` otherwise. For Proposition 7.19.9,
`f` takes the values `0, 1, …, N - 2` with `i - 1` repeated, so that its coefficient counts the
`T` with `i ∉ D(T)`; moving the repeated value from `i - 1` to `i` permutes the values of `f`.
The equality of the numbers of `T` with `D(T) = S` and with `D(T) = N - S` follows from the
equality of the numbers of `T` with `D(T) ⊆ S` and with `D(T) ⊆ N - S` by induction on `S`.

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable (R : Type*) [CommRing R] {lam mu : YoungDiagram}

/-! ### Contents of functions -/

/-- Two weakly increasing functions on `Fin n` with the same content are equal. -/
theorem eq_of_monotone_of_funContent_eq {n : ℕ} {f g : Fin n → ℕ} (hf : Monotone f)
    (hg : Monotone g) (h : funContent f = funContent g) : f = g := by
  classical
  have hm : Multiset.map f univ.val = Multiset.map g univ.val := by
    ext k
    rw [Multiset.count_map, Multiset.count_map]
    have := DFunLike.congr_fun h k
    rw [funContent_apply, funContent_apply] at this
    simpa [Finset.card, Finset.filter_val, eq_comm] using this
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at hm
  exact List.ofFn_injective
    (hm.eq_of_sortedLE (List.sortedLE_ofFn_iff.2 hf) (List.sortedLE_ofFn_iff.2 hg))

/-- Permuting the values and the arguments of `f` permutes its content. -/
theorem funContent_comp {n : ℕ} (f : Fin n → ℕ) (σ : Equiv.Perm ℕ) (π : Equiv.Perm (Fin n)) :
    funContent (σ ∘ f ∘ π) = Finsupp.embDomain σ.toEmbedding (funContent f) := by
  simp only [funContent, Function.comp_apply]
  rw [Equiv.sum_comp π (fun a => Finsupp.single (σ (f a)) 1)]
  rw [← Finsupp.embDomain.addMonoidHom_apply, map_sum]
  simp [Finsupp.embDomain_single]

/-! ### Coefficients of `L_α` and of `s_{λ/μ}` -/

/-- For `f : [n] → ℕ` weakly increasing, the coefficient of `x^f` in `L_α` is `1` if `f`
increases strictly at every element of `S_α`, and `0` otherwise. -/
theorem coeff_funContent_fundamentalQSym {n : ℕ} {f : Fin n → ℕ} (hf : Monotone f)
    (α : Composition n) :
    coeff (funContent f) (fundamentalQSym R α) =
      if ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → f a < f b then 1
      else 0 := by
  change (Nat.card {i : Fin n → ℕ // (Monotone i ∧
    ∀ a b : Fin n, b.val = a.val + 1 → a.val + 1 ∈ partialSumSet α → i a < i b) ∧
      funContent i = funContent f} : R) = _
  split_ifs with hQ
  · rw [Nat.card_eq_one_iff_exists.2 ⟨⟨f, ⟨hf, hQ⟩, rfl⟩, fun y =>
      Subtype.ext (eq_of_monotone_of_funContent_eq y.2.1.1 hf y.2.2)⟩, Nat.cast_one]
  · rw [Nat.card_eq_zero.2 (Or.inl ⟨fun y => hQ ?_⟩), Nat.cast_zero]
    rw [← eq_of_monotone_of_funContent_eq y.2.1.1 hf y.2.2]
    exact y.2.1.2

/-- `D(T) ⊆ [N - 1]`. -/
theorem skewSytDescentSet_subset_Icc (T : SkewStandardYoungTableau lam mu) :
    skewSytDescentSet T ⊆ Icc 1 ((lam.cells \ mu.cells).card - 1) := by
  intro i hi
  simp only [skewSytDescentSet, mem_filter, mem_range] at hi
  rw [mem_Icc]
  omega

/-- `f : [N] → ℕ` increases strictly at every descent of the standard tableau `T`. -/
def StrictAtDescents (f : Fin (lam.cells \ mu.cells).card → ℕ)
    (T : SkewStandardYoungTableau lam mu) : Prop :=
  ∀ a b : Fin (lam.cells \ mu.cells).card, b.val = a.val + 1 →
    a.val + 1 ∈ skewSytDescentSet T → f a < f b

/-- `StrictAtDescents f` is decidable. -/
instance instDecidablePredStrictAtDescents (f : Fin (lam.cells \ mu.cells).card → ℕ) :
    DecidablePred (StrictAtDescents f) :=
  fun T => by unfold StrictAtDescents; infer_instance

/-- The coefficient of `x^f` in `s_{λ/μ}`, `f : [N] → ℕ` weakly increasing, is the number of
standard tableaux `T` of shape `λ/μ` such that `f` increases strictly at every descent of `T`
(by Theorem 7.19.7). -/
theorem coeff_funContent_skewSchurFun (h : mu ≤ lam) {f : Fin (lam.cells \ mu.cells).card → ℕ}
    (hf : Monotone f) :
    coeff (funContent f) (skewSchurFun R lam mu) =
      (#{T : SkewStandardYoungTableau lam mu | StrictAtDescents f T} : R) := by
  classical
  rw [skewSchurFun_eq_sum_fundamentalQSym R h, map_sum]
  simp_rw [coeff_funContent_fundamentalQSym R hf,
    partialSumSet_compOfSet (skewSytDescentSet_subset_Icc _)]
  rw [Finset.sum_boole]
  rfl

/-- A symmetric series has the same coefficient at `x^d` and at `x^d` with its variables
permuted. -/
theorem coeff_embDomain_of_mem_permInvariant {s : MvPowerSeries ℕ R} (hs : s ∈ permInvariant R)
    (σ : Equiv.Perm ℕ) (d : ℕ →₀ ℕ) :
    coeff (Finsupp.embDomain σ.toEmbedding d) s = coeff d s := by
  have hσ : renameEquiv R σ s = s := Algebra.mem_iInf.1 hs σ
  have hσ' : rename (σ.toEmbedding : ℕ → ℕ) s = s := hσ
  conv_lhs => rw [← hσ']
  exact coeff_embDomain_rename _ _ _

/-- The number of standard tableaux `T` such that `f` increases strictly at the descents of `T`
is unchanged when the values and the arguments of `f` are permuted (as `s_{λ/μ}` is symmetric,
Theorem 7.10.2). -/
theorem card_filter_strictAtDescents_eq (h : mu ≤ lam)
    {f g : Fin (lam.cells \ mu.cells).card → ℕ} (hf : Monotone f) (hg : Monotone g)
    (σ : Equiv.Perm ℕ) (π : Equiv.Perm (Fin (lam.cells \ mu.cells).card))
    (hfg : g = σ ∘ f ∘ π) :
    #{T : SkewStandardYoungTableau lam mu | StrictAtDescents f T} =
      #{T : SkewStandardYoungTableau lam mu | StrictAtDescents g T} := by
  apply Nat.cast_injective (R := ℤ)
  have hs : skewSchurFun ℤ lam mu ∈ permInvariant ℤ :=
    (Algebra.mem_inf.1 (Submodule.mem_inf.1
      (skewSchurFun_mem_symmetricFunctionsDeg ℤ h)).1).1
  rw [← coeff_funContent_skewSchurFun ℤ h hf, ← coeff_funContent_skewSchurFun ℤ h hg, hfg,
    funContent_comp, coeff_embDomain_of_mem_permInvariant ℤ hs]

/-! ### Proposition 7.19.9 -/

/-- `a ↦ a` for `a < i` and `a ↦ a - 1` for `a ≥ i`: the values `0, …, n - 2` with `i - 1`
repeated. -/
def repeatFun (n i : ℕ) (a : Fin n) : ℕ := if (a : ℕ) < i then a else a - 1

/-- `repeatFun n i` is weakly increasing. -/
theorem monotone_repeatFun (n i : ℕ) : Monotone (repeatFun n i) := by
  intro a b hab
  have : (a : ℕ) ≤ b := hab
  simp only [repeatFun]
  split_ifs <;> omega

/-- For `1 ≤ i`, `repeatFun N i` increases strictly at every descent of `T` if and only if
`i ∉ D(T)`. -/
theorem strictAtDescents_repeatFun_iff {i : ℕ} (hi : 1 ≤ i)
    (T : SkewStandardYoungTableau lam mu) :
    StrictAtDescents (repeatFun _ i) T ↔ i ∉ skewSytDescentSet T := by
  constructor
  · intro hS hiD
    have hiN := mem_Icc.1 (skewSytDescentSet_subset_Icc T hiD)
    have := hS ⟨i - 1, by omega⟩ ⟨i, by omega⟩ (by simp only; omega)
      (by simpa only [show i - 1 + 1 = i by omega] using hiD)
    simp only [repeatFun] at this
    split_ifs at this <;> omega
  · intro hiD a b hab haD
    have : (a : ℕ) + 1 ≠ i := fun h => hiD (h ▸ haD)
    simp only [repeatFun]
    split_ifs <;> omega

/-- Moving the repeated value from `i - 1` to `i`. -/
theorem repeatFun_succ {n i : ℕ} (hi : 1 ≤ i) (hin : i + 1 < n) :
    repeatFun n (i + 1) =
      Equiv.swap (i - 1) i ∘ repeatFun n i ∘ Equiv.swap ⟨i - 1, by omega⟩ ⟨i + 1, hin⟩ := by
  funext a
  have key : ((Equiv.swap (⟨i - 1, by omega⟩ : Fin n) ⟨i + 1, hin⟩ a : Fin n) : ℕ) =
      if (a : ℕ) = i - 1 then i + 1 else if (a : ℕ) = i + 1 then i - 1 else a := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]
  simp only [Function.comp_apply, repeatFun, key]
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- For `1 ≤ i` and `i + 1 ≤ N - 1`, as many standard tableaux `T` of shape `λ/μ` have `i ∉ D(T)`
as have `i + 1 ∉ D(T)`. -/
theorem card_filter_not_mem_skewSytDescentSet_eq (h : mu ≤ lam) {i : ℕ} (hi : 1 ≤ i)
    (hiN : i + 1 ≤ (lam.cells \ mu.cells).card - 1) :
    #{T : SkewStandardYoungTableau lam mu | i ∉ skewSytDescentSet T} =
      #{T : SkewStandardYoungTableau lam mu | i + 1 ∉ skewSytDescentSet T} := by
  rw [← filter_congr fun T _ => strictAtDescents_repeatFun_iff hi T,
    ← filter_congr fun T _ => strictAtDescents_repeatFun_iff (i := i + 1) (by omega) T]
  exact card_filter_strictAtDescents_eq h (monotone_repeatFun _ _) (monotone_repeatFun _ _) _ _
    (repeatFun_succ hi (by omega))

/-! ### Reflection of descent sets -/

/-- `a ↦ #{s ∈ S | s ≤ a}`, weakly increasing, increasing strictly exactly at the elements
of `S`. -/
def cutFun (n : ℕ) (S : Finset ℕ) (a : Fin n) : ℕ := #{s ∈ S | s ≤ (a : ℕ)}

/-- `cutFun n S` is weakly increasing. -/
theorem monotone_cutFun (n : ℕ) (S : Finset ℕ) : Monotone (cutFun n S) :=
  fun _ _ hab => card_le_card (monotone_filter_right S fun _ _ h => h.trans hab)

/-- `cutFun N S` increases strictly at every descent of `T` if and only if `D(T) ⊆ S`. -/
theorem strictAtDescents_cutFun_iff (S : Finset ℕ) (T : SkewStandardYoungTableau lam mu) :
    StrictAtDescents (cutFun _ S) T ↔ skewSytDescentSet T ⊆ S := by
  constructor
  · intro hS j hj
    have hjN := mem_Icc.1 (skewSytDescentSet_subset_Icc T hj)
    by_contra hjS
    have := hS ⟨j - 1, by omega⟩ ⟨j, by omega⟩ (by simp only; omega)
      (by simpa only [show j - 1 + 1 = j by omega] using hj)
    have heq : ({s ∈ S | s ≤ j} : Finset ℕ) = {s ∈ S | s ≤ j - 1} :=
      filter_congr fun s hs => by grind
    simp only [cutFun, heq] at this
    exact lt_irrefl _ this
  · intro hsub a b hab haD
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨(a : ℕ) + 1, by simp [hsub haD, hab], by simp⟩
    · intro s hs
      simp only [mem_filter] at hs ⊢
      exact ⟨hs.1, by omega⟩

/-- `k ↦ m - k` on `[0, m]`, the identity elsewhere. -/
def reflectPerm (m : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm (fun k => if k ≤ m then m - k else k) fun k => by
    dsimp only
    split_ifs <;> omega

/-- `reflectPerm m k = m - k` for `k ≤ m`. -/
theorem reflectPerm_apply_of_le {m k : ℕ} (h : k ≤ m) : reflectPerm m k = m - k :=
  if_pos h

/-- For `S ⊆ [n - 1]`, `cutFun n (n - S)` is `cutFun n S` with its arguments reversed and its
values reflected by `reflectPerm #S`. -/
theorem cutFun_image_tsub {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    cutFun n (S.image (n - ·)) = ⇑(reflectPerm (#S)) ∘ cutFun n S ∘ ⇑Fin.revPerm := by
  funext a
  have hle : cutFun n S (Fin.revPerm a) ≤ #S := card_filter_le _ _
  rw [Function.comp_apply, Function.comp_apply, reflectPerm_apply_of_le hle]
  have hsplit := card_filter_add_card_filter_not (s := S)
    fun s => s ≤ ((Fin.revPerm a : Fin n) : ℕ)
  have hrev : ((Fin.revPerm a : Fin n) : ℕ) = n - (a + 1) := by simp [Fin.val_rev]
  have ha := a.isLt
  simp only [cutFun]
  rw [filter_image, card_image_of_injOn]
  · rw [← hsplit, Nat.add_sub_cancel_left]
    congr 1
    refine filter_congr fun s hs => ?_
    have := mem_Icc.1 (hS hs)
    rw [hrev]
    omega
  · intro x hx y hy hxy
    have := mem_Icc.1 (hS (mem_filter.1 hx).1)
    have := mem_Icc.1 (hS (mem_filter.1 hy).1)
    simp only at hxy
    omega

/-- If `S ⊆ [n - 1]` then `n - S ⊆ [n - 1]`. -/
theorem image_tsub_subset_Icc {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    S.image (n - ·) ⊆ Icc 1 (n - 1) := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
  have := mem_Icc.1 (hS hs)
  rw [mem_Icc]
  omega

/-- `n - (n - S) = S` for `S ⊆ [n - 1]`. -/
theorem image_tsub_image_tsub {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    (S.image (n - ·)).image (n - ·) = S := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := S)]
  refine image_congr fun x hx => ?_
  have := mem_Icc.1 (hS hx)
  simp only [Function.comp_apply, id]
  omega

/-- `#{T | D(T) ⊆ S} = #{T | D(T) ⊆ N - S}`. -/
theorem card_filter_skewSytDescentSet_subset_eq_image_tsub (h : mu ≤ lam) {S : Finset ℕ}
    (hS : S ⊆ Icc 1 ((lam.cells \ mu.cells).card - 1)) :
    #{T : SkewStandardYoungTableau lam mu | skewSytDescentSet T ⊆ S} =
      #{T : SkewStandardYoungTableau lam mu |
        skewSytDescentSet T ⊆ S.image ((lam.cells \ mu.cells).card - ·)} := by
  rw [← filter_congr fun T _ => strictAtDescents_cutFun_iff S T,
    ← filter_congr fun T _ =>
      strictAtDescents_cutFun_iff (S.image ((lam.cells \ mu.cells).card - ·)) T]
  exact card_filter_strictAtDescents_eq h (monotone_cutFun _ _) (monotone_cutFun _ _) _ _
    (cutFun_image_tsub hS)

/-- `#{T | D(T) ⊆ S} = ∑_{U ⊆ S} #{T | D(T) = U}`. -/
theorem card_filter_skewSytDescentSet_subset (S : Finset ℕ) :
    #{T : SkewStandardYoungTableau lam mu | skewSytDescentSet T ⊆ S} =
      ∑ U ∈ S.powerset, #{T : SkewStandardYoungTableau lam mu | skewSytDescentSet T = U} := by
  rw [card_eq_sum_card_fiberwise (f := skewSytDescentSet) (t := S.powerset)
    fun T hT => by simpa using hT]
  refine sum_congr rfl fun U hU => ?_
  rw [filter_filter]
  congr 1
  exact filter_congr fun T _ => ⟨And.right, by rintro rfl; exact ⟨mem_powerset.1 hU, rfl⟩⟩

/-- The step `c_α = c_{α*}` of the proof of Proposition 7.19.11 (p. 364): if
`s_{λ/μ} = ∑_α c_α L_α`, then `c_α = c_{α*}`, `α* = (α_k, …, α_1)`. By Theorem 7.19.7, `c_α` is
the number of standard tableaux `T` of shape `λ/μ` with `D(T) = S_α`, and `S_{α*} = N - S_α`,
`N = |λ/μ|`: for `S ⊆ [N - 1]`, as many `T` have `D(T) = S` as have `D(T) = N - S`. Hence
`∑_T q^{comaj(T)} = ∑_T q^{maj(T)}`. -/
@[enumerative_combinatorics "lem_7_19_p364_card_descentSet_reflect"]
theorem card_filter_skewSytDescentSet_eq_image_tsub (h : mu ≤ lam) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 ((lam.cells \ mu.cells).card - 1)) :
    #{T : SkewStandardYoungTableau lam mu | skewSytDescentSet T = S} =
      #{T : SkewStandardYoungTableau lam mu |
        skewSytDescentSet T = S.image ((lam.cells \ mu.cells).card - ·)} := by
  induction S using Finset.strongInduction with
  | H S ih =>
    have hS' := image_tsub_subset_Icc hS
    have h1 := card_filter_skewSytDescentSet_subset (lam := lam) (mu := mu) S
    have h2 := card_filter_skewSytDescentSet_subset (lam := lam) (mu := mu)
      (S.image (#(lam.cells \ mu.cells) - ·))
    rw [← add_sum_erase _ _ (mem_powerset_self _)] at h1 h2
    have h3 := card_filter_skewSytDescentSet_subset_eq_image_tsub h hS
    have h4 : ∑ U ∈ S.powerset.erase S,
          #{T : SkewStandardYoungTableau lam mu | skewSytDescentSet T = U} =
        ∑ V ∈ (S.image (#(lam.cells \ mu.cells) - ·)).powerset.erase
            (S.image (#(lam.cells \ mu.cells) - ·)),
          #{T : SkewStandardYoungTableau lam mu | skewSytDescentSet T = V} := by
      refine sum_nbij' (fun U => U.image (#(lam.cells \ mu.cells) - ·))
        (fun V => V.image (#(lam.cells \ mu.cells) - ·)) ?_ ?_ ?_ ?_ ?_
      · intro U hU
        simp only [mem_erase, mem_powerset] at hU ⊢
        refine ⟨fun he => hU.1 ?_, image_subset_image hU.2⟩
        rw [← image_tsub_image_tsub (hU.2.trans hS), he, image_tsub_image_tsub hS]
      · intro V hV
        simp only [mem_erase, mem_powerset] at hV ⊢
        refine ⟨fun he => hV.1 ?_, ?_⟩
        · rw [← image_tsub_image_tsub (hV.2.trans hS'), he]
        · conv_rhs => rw [← image_tsub_image_tsub hS]
          exact image_subset_image hV.2
      · intro U hU
        simp only [mem_erase, mem_powerset] at hU
        exact image_tsub_image_tsub (hU.2.trans hS)
      · intro V hV
        simp only [mem_erase, mem_powerset] at hV
        exact image_tsub_image_tsub (hV.2.trans hS')
      · intro U hU
        simp only [mem_erase, mem_powerset] at hU
        exact ih U (ssubset_of_subset_of_ne hU.2 hU.1) (hU.2.trans hS)
    omega

end EnumerativeCombinatorics
