/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Eulerian.Basic
public import EnumerativeCombinatorics.Poset.Graded

/-!
# The `ab`-index of a graded poset and its chains

Stanley, *Enumerative Combinatorics* Vol. 1, Section 3.17, pp. 359-360. For a graded poset `P`
with `0̂, 1̂` of rank `n`, `α_P(S)` counts the chains of `P` with rank set `S`, so
`Ψ_P(a + b, b) = ∑_S α_P(S) u_S` is a sum over the chains `c` of `(0̂,1̂)` of the words `u_{ρ(c)}`.
Substituting back `a ↦ a - b` and splitting a chain at its largest element gives the recursion
behind (3.80) and (3.81).

## Main definitions

* `abShiftInv`: the algebra map `a ↦ a - b`, `b ↦ b`, inverse to `abShift`.
* `abWord`: the word `e₁ ⋯ e_{n-1}` with `eᵢ = q` for `i ∈ S` and `eᵢ = p` otherwise.
* `chainsInIoo s u`: the chains of `P` contained in the open interval `(s,u)`.
* `chainWordSum`: the sum of the words `abWord` of the rank sets of the chains of `(s,u)`.
* `chainTuples k s u`: the strictly increasing sequences `s = t₀ < ⋯ < t_k = u`.
* `chainProd`, `chainProdSum`: the products `p^{ℓ(t₀,t₁)-1} q ⋯ q p^{ℓ(t_{k-1},t_k)-1}` along the
  chains `s = t₀ < ⋯ < t_k = u`, and their sum.

## Main results

* `abShift_charMonomial`: `u_S(a + b, b) = ∑_{S ⊆ T ⊆ [n-1]} u_T`.
* `sum_powerset_flagH`: `∑_{T ⊆ S} β_P(T) = α_P(S)`, the inversion of (3.52).
* `flagF_eq_card_chains_of_subset_Icc`: `α_P(T)` is the number of chains with rank set `T`.
* `sum_flagF_smul_charMonomial_eq_sum_chainsInIoo`: `∑_S α_P(S) u_S = ∑_c u_{ρ(c)}`.
* `chainWordSum_eq`, `chainProdSum_eq`: the two chain sums satisfy the recursion (3.81).
* `chainWordSum_eq_chainProdSum`: hence they agree.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-! ### Words in `ℤ⟨a,b⟩` -/

section Words

/-- The algebra map `a ↦ a - b`, `b ↦ b` of `ℤ⟨a,b⟩`, inverse to `abShift`. -/
noncomputable def abShiftInv : FreeAlgebra ℤ ABLetter →ₐ[ℤ] FreeAlgebra ℤ ABLetter :=
  FreeAlgebra.lift ℤ fun x => match x with
    | .a => FreeAlgebra.ι ℤ ABLetter.a - FreeAlgebra.ι ℤ ABLetter.b
    | .b => FreeAlgebra.ι ℤ ABLetter.b

/-- `abShiftInv` is a left inverse of `abShift`. -/
theorem abShiftInv_abShift (P : FreeAlgebra ℤ ABLetter) : abShiftInv (abShift P) = P := by
  have h : abShiftInv.comp abShift = AlgHom.id ℤ _ := by
    ext x
    cases x <;> simp [abShiftInv, abShift]
  exact AlgHom.congr_fun h P

/-- The word `e₁ ⋯ e_{n-1}` with `eᵢ = q` for `i ∈ S` and `eᵢ = p` otherwise. -/
noncomputable def abWord (n : ℕ) (S : Finset ℕ) (p q : FreeAlgebra ℤ ABLetter) :
    FreeAlgebra ℤ ABLetter :=
  ((List.range' 1 (n - 1)).map fun i => if i ∈ S then q else p).prod

/-- The monomial `u_S` is the word `abWord n S a b`. -/
theorem charMonomial_eq_abWord (n : ℕ) (S : Finset ℕ) :
    charMonomial n S =
      abWord n S (FreeAlgebra.ι ℤ ABLetter.a) (FreeAlgebra.ι ℤ ABLetter.b) := by
  simp only [charMonomial, abWord, apply_ite (FreeAlgebra.ι ℤ)]

/-- Substituting `a ↦ a - b` in `u_S` gives the word `abWord n S (a - b) b`. -/
theorem abShiftInv_charMonomial (n : ℕ) (S : Finset ℕ) :
    abShiftInv (charMonomial n S) =
      abWord n S (FreeAlgebra.ι ℤ ABLetter.a - FreeAlgebra.ι ℤ ABLetter.b)
        (FreeAlgebra.ι ℤ ABLetter.b) := by
  simp only [charMonomial, abWord, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  by_cases h : i ∈ S <;> simp [h, abShiftInv]

/-- For a duplicate-free list `L`, `∏_{i ∈ L} (f i + g i) = ∑_{T ⊆ L} ∏_{i ∈ L} eᵢ` with
`eᵢ = g i` for `i ∈ T` and `eᵢ = f i` otherwise, the products taken in list order. -/
theorem list_prod_map_add_eq_sum_powerset {R : Type*} [Semiring R] (f g : ℕ → R)
    (L : List ℕ) (hL : L.Nodup) :
    (L.map fun i => f i + g i).prod =
      ∑ T ∈ L.toFinset.powerset, (L.map fun i => if i ∈ T then g i else f i).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    have hi : i ∉ L.toFinset := by simpa using hL.1
    rw [List.map_cons, List.prod_cons, ih hL.2, List.toFinset_cons, sum_powerset_insert hi,
      add_mul, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun T hT => ?_
      have hiT : i ∉ T := fun h => hi (mem_powerset.1 hT h)
      simp [hiT]
    · refine sum_congr rfl fun T hT => ?_
      simp only [List.map_cons, List.prod_cons, mem_insert, true_or, if_true]
      congr 2
      refine List.map_congr_left fun j hj => ?_
      have hji : j ≠ i := fun h => hL.1 (h ▸ hj)
      simp [hji]

/-- The entries of `List.range' 1 (n - 1)` form the set `[1, n - 1]`. -/
theorem toFinset_range'_one (n : ℕ) : (List.range' 1 (n - 1)).toFinset = Icc 1 (n - 1) := by
  ext i
  simp only [List.mem_toFinset, List.mem_range'_1, mem_Icc]
  omega

/-- `u_S(a + b, b) = ∑_{S ⊆ T ⊆ [n-1]} u_T`. -/
theorem abShift_charMonomial (n : ℕ) {S : Finset ℕ} (hS : S ⊆ Icc 1 (n - 1)) :
    abShift (charMonomial n S) =
      ∑ T ∈ (Icc 1 (n - 1)).powerset, if S ⊆ T then charMonomial n T else 0 := by
  have h1 : abShift (charMonomial n S) =
      ((List.range' 1 (n - 1)).map fun i =>
        (if i ∈ S then 0 else FreeAlgebra.ι ℤ ABLetter.a) + FreeAlgebra.ι ℤ ABLetter.b).prod := by
    simp only [charMonomial, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    by_cases h : i ∈ S <;> simp [h, abShift]
  rw [h1, list_prod_map_add_eq_sum_powerset _ _ _ List.nodup_range', toFinset_range'_one]
  refine sum_congr rfl fun T _ => ?_
  split_ifs with hST
  · simp only [charMonomial]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    by_cases hT : i ∈ T
    · simp [hT]
    · have hiS : i ∉ S := fun h => hT (hST h)
      simp [hT, hiS]
  · obtain ⟨i, hiS, hiT⟩ := not_subset.1 hST
    refine List.prod_eq_zero (List.mem_map.2 ⟨i, ?_, by simp [hiS, hiT]⟩)
    have := mem_Icc.1 (hS hiS)
    rw [List.mem_range'_1]
    omega

end Words

/-! ### The inversion of (3.52) -/

section Inversion

variable (α : Type*) [PartialOrder α] [Fintype α]

/-- `∑_{T ⊆ S} β_P(T) = α_P(S)`, the inversion of the definition (3.52) of the flag
`h`-vector. -/
theorem sum_powerset_flagH (S : Finset ℕ) :
    ∑ T ∈ S.powerset, flagH α T = (flagF α S : ℤ) := by
  simp only [flagH]
  rw [sum_sigma']
  refine (sum_bij' (t := S.powerset.sigma fun U => (S \ U).powerset)
    (g := fun x => (-1) ^ #x.2 * (flagF α x.1 : ℤ))
    (fun x _ => (⟨x.2, x.1 \ x.2⟩ : Σ _ : Finset ℕ, Finset ℕ))
    (fun x _ => (⟨x.1 ∪ x.2, x.1⟩ : Σ _ : Finset ℕ, Finset ℕ)) ?_ ?_ ?_ ?_ ?_).trans ?_
  · rintro ⟨T, U⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, sdiff_subset_sdiff h.1 le_rfl⟩
  · rintro ⟨U, V⟩ h
    simp only [mem_sigma, mem_powerset, subset_sdiff] at h ⊢
    exact ⟨union_subset h.1 h.2.1, subset_union_left⟩
  · rintro ⟨T, U⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [union_sdiff_of_subset h.2]
  · rintro ⟨U, V⟩ h
    simp only [mem_sigma, mem_powerset, subset_sdiff] at h
    simp [union_sdiff_left, h.2.2.sdiff_eq_left]
  · rintro ⟨T, U⟩ _
    rfl
  · rw [sum_sigma]
    simp_rw [← sum_mul]
    rw [sum_eq_single S]
    · simp
    · intro U hU hUS
      rw [sum_powerset_neg_one_pow_card, if_neg, zero_mul]
      intro h
      exact hUS (subset_antisymm (mem_powerset.1 hU) (sdiff_eq_empty_iff_subset.1 h))
    · exact fun h => absurd (mem_powerset_self S) h

end Inversion

/-! ### Ranks in graded posets -/

section Graded

variable {β : Type*} [PartialOrder β]

/-- Two comparable elements are ordered as their ranks are. -/
theorem le_of_posetRank_le (hP : IsGraded β) {x y : β} (hxy : x ≤ y ∨ y ≤ x)
    (h : posetRank x ≤ posetRank y) : x ≤ y := by
  rcases hxy with hxy | hyx
  · exact hxy
  · rcases hyx.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact absurd h (not_le.2 (hP.posetRank_strictMono hlt))

variable [Fintype β] [BoundedOrder β]

open Classical in
/-- In a graded poset of rank `n` with `0̂, 1̂` and `T ⊆ [n-1]`, every maximal chain of the
rank-selected subposet `P_T` contains an element of each rank in `T`. -/
theorem exists_mem_posetRank_eq_of_isMaxChain {n : ℕ} (hP : IsGradedOfRank β n) {T : Finset ℕ}
    (hT : T ⊆ Icc 1 (n - 1)) {C : Set (rankSelected β T)} (hC : IsMaxChain (· ≤ ·) C) :
    ∀ r ∈ T, ∃ x ∈ C, posetRank (x : β) = r := by
  obtain ⟨-, hG, hmax⟩ := isGradedOfRank_iff.1 hP
  have htop : posetRank (⊤ : β) = n := hmax ⊤ isMax_top
  have hbot : posetRank (⊥ : β) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  intro r hr
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hr' := mem_Icc.1 (hT hr)
  let E : Finset β :=
    insert ⊥ (insert ⊤ (univ.filter fun y => ∃ h : y ∈ rankSelected β T, ⟨y, h⟩ ∈ C))
  have hE : ∀ x ∈ E, ∀ y ∈ E, x ≤ y ∨ y ≤ x := by
    intro x hx y hy
    simp only [E, mem_insert, mem_filter, mem_univ, true_and] at hx hy
    rcases hx with rfl | rfl | ⟨hx, hxC⟩ <;> rcases hy with rfl | rfl | ⟨hy, hyC⟩ <;>
      first | simp | exact hC.1.total hxC hyC
  obtain ⟨lo, hlo, hlomax⟩ := exists_max_image (E.filter fun x => posetRank x < r) posetRank
    ⟨⊥, by simp [E, hbot]; omega⟩
  obtain ⟨hi, hhi, hhimin⟩ := exists_min_image (E.filter fun x => r < posetRank x) posetRank
    ⟨⊤, by simp [E, htop]; omega⟩
  rw [mem_filter] at hlo hhi
  have hlohi : lo ≤ hi := le_of_posetRank_le hG (hE _ hlo.1 _ hhi.1) (by omega)
  -- Between `lo ≤ hi` there are elements of every intermediate rank.
  have hbetween : ∀ b : β, lo ≤ b → r ≤ posetRank b → ∃ y, lo ≤ y ∧ y ≤ b ∧ posetRank y = r := by
    intro b hab hrb
    induction b using WellFoundedLT.induction with
    | _ b ih =>
      rcases hrb.eq_or_lt with h | h
      · exact ⟨b, hab, le_rfl, h.symm⟩
      · have hab' : lo < b := lt_of_le_of_ne hab (by rintro rfl; omega)
        obtain ⟨c, hac, hcb⟩ := exists_le_covBy_of_lt hab'
        have := hG.posetRank_covBy hcb
        obtain ⟨y, h1, h2, h3⟩ := ih c hcb.lt hac (by omega)
        exact ⟨y, h1, h2.trans hcb.le, h3⟩
  obtain ⟨y, hly, hyh, hyr⟩ := hbetween hi hlohi hhi.2.le
  refine hne ⟨y, mem_rankSelected_iff.2 (hyr ▸ hr)⟩
    (IsMaxChain.mem_of_forall_comparable hC fun x hx => ?_) hyr
  have hxE : (x : β) ∈ E :=
    mem_insert_of_mem (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, x.2, hx⟩))
  rcases lt_or_gt_of_ne (hne x hx) with h | h
  · have h1 := hlomax x (mem_filter.2 ⟨hxE, h⟩)
    exact Or.inl ((le_of_posetRank_le hG (hE _ hxE _ hlo.1) h1).trans hly :)
  · have h1 := hhimin x (mem_filter.2 ⟨hxE, h⟩)
    exact Or.inr (hyh.trans (le_of_posetRank_le hG (hE _ hhi.1 _ hxE) h1) :)

omit [BoundedOrder β] in
open Classical in
/-- A chain of `P` whose set of ranks is `T` is a maximal chain of the rank-selected subposet
`P_T`. -/
theorem isMaxChain_rankSelected_of_image_posetRank_eq (hG : IsGraded β) {T : Finset ℕ}
    {c : Finset β} (hch : IsChain (· ≤ ·) (c : Set β)) (himg : c.image posetRank = T) :
    IsMaxChain (· ≤ ·) {x : rankSelected β T | (x : β) ∈ c} := by
  refine ⟨fun x hx y hy hxy => hch hx hy fun h => hxy (Subtype.ext h),
    fun D hD hCD => subset_antisymm hCD fun x hx => ?_⟩
  have hxr : posetRank (x : β) ∈ c.image posetRank := by
    rw [himg]
    exact mem_rankSelected_iff.1 x.2
  obtain ⟨y, hyc, hyr⟩ := mem_image.1 hxr
  have hyR : y ∈ rankSelected β T :=
    mem_rankSelected_iff.2 (by rw [← himg]; exact mem_image_of_mem _ hyc)
  have hyD : (⟨y, hyR⟩ : rankSelected β T) ∈ D := hCD (show y ∈ c from hyc)
  obtain rfl : x = ⟨y, hyR⟩ := by
    rcases hD.total hx hyD with h' | h'
    · exact le_antisymm h'
        (le_of_posetRank_le (x := y) (y := (x : β)) hG (Or.inr h') hyr.le :)
    · exact le_antisymm
        (le_of_posetRank_le (x := (x : β)) (y := y) hG (Or.inr h') hyr.symm.le :) h'
  exact hyc

open Classical in
/-- For `P` graded of rank `n` with `0̂, 1̂` and `T ⊆ [n-1]`, `α_P(T)` is the number of chains of
`P` whose set of ranks is `T`. -/
theorem flagF_eq_card_chains_of_subset_Icc {n : ℕ} (hP : IsGradedOfRank β n) {T : Finset ℕ}
    (hT : T ⊆ Icc 1 (n - 1)) :
    flagF β T = #{c : Finset β | IsChain (· ≤ ·) (c : Set β) ∧ c.image posetRank = T} := by
  obtain ⟨-, hG, -⟩ := isGradedOfRank_iff.1 hP
  let R := rankSelected β T
  let toF : Set R → Finset β := fun C => univ.filter fun y => ∃ h : y ∈ R, ⟨y, h⟩ ∈ C
  have mem_toF : ∀ C y, y ∈ toF C ↔ ∃ h : y ∈ R, ⟨y, h⟩ ∈ C := fun C y => by simp [toF]
  rw [flagF, numMaxChains, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun C => ⟨toF C.1, ?_⟩
      invFun := fun c => ⟨{x | (x : β) ∈ c.1}, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun x hx y hy hxy => ?_, ?_⟩
    · obtain ⟨hx, hxC⟩ := (mem_toF _ _).1 (by simpa using hx)
      obtain ⟨hy, hyC⟩ := (mem_toF _ _).1 (by simpa using hy)
      exact C.2.1 hxC hyC fun h => hxy (congrArg Subtype.val h)
    · ext r
      simp only [mem_image, mem_toF]
      constructor
      · rintro ⟨y, ⟨hy, -⟩, rfl⟩
        exact mem_rankSelected_iff.1 hy
      · intro hr
        obtain ⟨x, hx, hxr⟩ := exists_mem_posetRank_eq_of_isMaxChain hP hT C.2 r hr
        exact ⟨x, ⟨x.2, hx⟩, hxr⟩
  · obtain ⟨c, hc⟩ := c
    simp only [mem_filter, mem_univ, true_and] at hc
    exact isMaxChain_rankSelected_of_image_posetRank_eq hG hc.1 hc.2
  · intro C
    ext x
    simp [mem_toF]
  · intro c
    obtain ⟨c, hc⟩ := c
    simp only [mem_filter, mem_univ, true_and] at hc
    ext y
    simp only [mem_toF]
    exact ⟨fun ⟨_, h⟩ => h,
      fun h => ⟨mem_rankSelected_iff.2 (by rw [← hc.2]; exact mem_image_of_mem _ h), h⟩⟩

end Graded

/-! ### Chains in open intervals -/

section Chains

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

open Classical in
/-- The chains of `P` lying in the open interval `(s,u)`. -/
noncomputable def chainsInIoo (s u : α) : Finset (Finset α) :=
  (Ioo s u).powerset.filter fun c => IsChain (· ≤ ·) (c : Set α)

/-- A set lies in `chainsInIoo s u` iff it is a chain contained in `(s,u)`. -/
theorem mem_chainsInIoo {s u : α} {c : Finset α} :
    c ∈ chainsInIoo s u ↔ c ⊆ Ioo s u ∧ IsChain (· ≤ ·) (c : Set α) := by
  simp [chainsInIoo]

/-- The sum `∑_c w_c` over the chains `c` of `(s,u)`, where `w_c` is the word `abWord` of the
set `{ρ(y) - ρ(s) : y ∈ c}` of length `ρ(u) - ρ(s) - 1`. -/
noncomputable def chainWordSum (p q : FreeAlgebra ℤ ABLetter) (s u : α) :
    FreeAlgebra ℤ ABLetter :=
  ∑ c ∈ chainsInIoo s u,
    abWord (posetRank u - posetRank s) (c.image fun y => posetRank y - posetRank s) p q

end Chains

/-! ### Splitting words -/

/-- The word of the empty set is `p ^ (N - 1)`. -/
theorem abWord_empty (N : ℕ) (p q : FreeAlgebra ℤ ABLetter) : abWord N ∅ p q = p ^ (N - 1) := by
  simp [abWord, List.map_const', List.prod_replicate]

/-- If `1 ≤ m < N` and every element of `S` is below `m`, then the word of `insert m S` of
length `N - 1` is `abWord m S p q * q * p ^ (N - m - 1)`. -/
theorem abWord_insert {N m : ℕ} {S : Finset ℕ} (p q : FreeAlgebra ℤ ABLetter) (hm1 : 1 ≤ m)
    (hmN : m < N) (hS : ∀ i ∈ S, i < m) :
    abWord N (insert m S) p q = abWord m S p q * q * p ^ (N - m - 1) := by
  unfold abWord
  rw [show N - 1 = (m - 1) + (N - m - 1 + 1) by omega, ← List.range'_append_1,
    show 1 + (m - 1) = m by omega, List.range'_succ, List.map_append, List.prod_append,
    List.map_cons, List.prod_cons, mul_assoc]
  congr 1
  · congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range'_1] at hi
    simp [show i ≠ m by omega]
  · simp only [mem_insert, true_or, if_true]
    congr 1
    rw [List.map_congr_left (g := fun _ => p), List.map_const', List.prod_replicate,
      List.length_range']
    intro i hi
    rw [List.mem_range'_1] at hi
    have h3 : i ∉ S := fun h => by have := hS i h; omega
    simp [show i ≠ m by omega, h3]

/-! ### The recursion of `chainWordSum` -/

section Recursion

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

omit [LocallyFiniteOrder α] in
/-- If `t₁` lies above every element of `c₁`, `t₂` above every element of `c₂`, and
`insert t₁ c₁ = insert t₂ c₂`, then `t₁ = t₂` and `c₁ = c₂`. -/
theorem eq_and_eq_of_insert_eq_of_forall_lt [DecidableEq α] {t₁ t₂ : α} {c₁ c₂ : Finset α}
    (h₁ : ∀ x ∈ c₁, x < t₁) (h₂ : ∀ x ∈ c₂, x < t₂) (heq : insert t₁ c₁ = insert t₂ c₂) :
    t₁ = t₂ ∧ c₁ = c₂ := by
  have ht₁ : t₁ ∉ c₁ := fun h => lt_irrefl _ (h₁ _ h)
  have ht₂ : t₂ ∉ c₂ := fun h => lt_irrefl _ (h₂ _ h)
  have a1 : t₁ ∈ insert t₂ c₂ := heq ▸ mem_insert_self _ _
  have a2 : t₂ ∈ insert t₁ c₁ := heq.symm ▸ mem_insert_self _ _
  obtain rfl : t₁ = t₂ := by
    rcases mem_insert.1 a1 with h | h
    · exact h
    · rcases mem_insert.1 a2 with h' | h'
      · exact h'.symm
      · exact absurd ((h₂ _ h).trans (h₁ _ h')) (lt_irrefl _)
  exact ⟨rfl, by rw [← erase_insert ht₁, heq, erase_insert ht₂]⟩

omit [LocallyFiniteOrder α] in
/-- A nonempty finite chain has an element lying above all of its other elements. -/
theorem exists_mem_forall_mem_erase_lt [DecidableEq α] {c : Finset α}
    (hne : c.Nonempty) (hch : IsChain (· ≤ ·) (c : Set α)) :
    ∃ t ∈ c, ∀ y ∈ c.erase t, y < t := by
  obtain ⟨t, ht, hmax⟩ := c.exists_maximal hne
  refine ⟨t, ht, fun y hy => ?_⟩
  obtain ⟨hyt, hy⟩ := mem_erase.1 hy
  exact ((hch.total hy ht).resolve_right fun h => hyt (le_antisymm (hmax hy h) h)).lt_of_ne hyt

/-- `w(s,u) = p^{ρ(s,u)-1} + ∑_{t ∈ (s,u)} w(s,t) q p^{ρ(t,u)-1}`. -/
theorem chainWordSum_eq (hP : IsGraded α) (p q : FreeAlgebra ℤ ABLetter) (s u : α) :
    chainWordSum p q s u = p ^ (posetRank u - posetRank s - 1) +
      ∑ t ∈ Ioo s u, chainWordSum p q s t * q * p ^ (posetRank u - posetRank t - 1) := by
  classical
  have hmono := hP.posetRank_strictMono
  unfold chainWordSum
  rw [← add_sum_erase _ _ (show (∅ : Finset α) ∈ chainsInIoo s u by
    simp [mem_chainsInIoo, IsChain.empty])]
  congr 1
  · simp [abWord_empty]
  · symm
    simp_rw [sum_mul]
    rw [sum_sigma']
    refine sum_bij (fun x _ => insert x.1 x.2) ?_ ?_ ?_ ?_
    · rintro ⟨t, c⟩ h
      simp only [mem_sigma, mem_Ioo, mem_chainsInIoo] at h
      obtain ⟨⟨hst, htu⟩, hc, hch⟩ := h
      refine mem_erase.2 ⟨insert_ne_empty _ _, mem_chainsInIoo.2 ⟨?_, ?_⟩⟩
      · exact insert_subset (mem_Ioo.2 ⟨hst, htu⟩) (hc.trans (Ioo_subset_Ioo_right htu.le))
      · rw [coe_insert]
        exact hch.insert fun b hb _ => Or.inr (mem_Ioo.1 (hc hb)).2.le
    · rintro ⟨t₁, c₁⟩ h₁ ⟨t₂, c₂⟩ h₂ heq
      simp only [mem_sigma, mem_chainsInIoo] at h₁ h₂
      simp only at heq
      obtain ⟨rfl, rfl⟩ := eq_and_eq_of_insert_eq_of_forall_lt
        (fun x hx => (mem_Ioo.1 (h₁.2.1 hx)).2) (fun x hx => (mem_Ioo.1 (h₂.2.1 hx)).2) heq
      rfl
    · intro c hc
      obtain ⟨hne, hcs, hch⟩ := (mem_erase.1 hc).imp_right mem_chainsInIoo.1
      obtain ⟨t, ht, hlt⟩ := exists_mem_forall_mem_erase_lt (nonempty_iff_ne_empty.2 hne) hch
      refine ⟨⟨t, c.erase t⟩, ?_, insert_erase ht⟩
      simp only [mem_sigma, mem_chainsInIoo]
      exact ⟨hcs ht, fun y hy => mem_Ioo.2 ⟨(mem_Ioo.1 (hcs (mem_of_mem_erase hy))).1, hlt y hy⟩,
        hch.mono (by simp)⟩
    · rintro ⟨t, c⟩ h
      simp only [mem_sigma, mem_Ioo, mem_chainsInIoo] at h
      obtain ⟨⟨hst, htu⟩, hc, -⟩ := h
      have h1 := hmono hst
      have h2 := hmono htu
      simp only
      rw [image_insert, abWord_insert p q (by omega) (by omega)]
      · congr 2
        omega
      · intro i hi
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
        have h3 := hmono (mem_Ioo.1 (hc hy)).1
        have h4 := hmono (mem_Ioo.1 (hc hy)).2
        omega

end Recursion

/-! ### Intervals of a graded poset -/

section Interval

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

/-- An interval `[s,u]` of a graded poset is graded of rank `ρ(u) - ρ(s)`, with rank function
`y ↦ ρ(y) - ρ(s)`. -/
theorem IsGraded.isGradedOfRank_Icc_posetRank_sub (hP : IsGraded α) {s u : α} (hsu : s ≤ u) :
    IsGradedOfRank (Set.Icc s u) (posetRank u - posetRank s) ∧
      ∀ y : Set.Icc s u, posetRank y = posetRank (y : α) - posetRank s := by
  have hmono := hP.posetRank_strictMono.monotone
  have : Nonempty (Set.Icc s u) := ⟨⟨s, le_rfl, hsu⟩⟩
  have : Finite (Set.Icc s u) := (Set.finite_Icc s u).to_subtype
  refine isGradedOfRank_of_rankFn (fun y : Set.Icc s u => posetRank (y : α) - posetRank s) ?_ ?_ ?_
  · intro y hy
    have : (y : α) ≤ s := hy (show (⟨s, le_rfl, hsu⟩ : Set.Icc s u) ≤ y from y.2.1)
    simp [le_antisymm this y.2.1]
  · intro y z hyz
    have hcov : (y : α) ⋖ z := ⟨hyz.1, fun c h1 h2 =>
      hyz.2 (c := ⟨c, y.2.1.trans h1.le, h2.le.trans z.2.2⟩) h1 h2⟩
    have h1 := hP.posetRank_covBy hcov
    have h2 := hmono y.2.1
    omega
  · intro y hy
    have : u ≤ (y : α) := hy (show y ≤ (⟨u, hsu, le_rfl⟩ : Set.Icc s u) from y.2.2)
    simp [le_antisymm y.2.2 this]

/-- A sum over the chains of the interval `[s,u]`, indexed by their rank sets, equals the same
sum over the chains of `P` in `(s,u)` with ranks shifted by `ρ(s)`. -/
theorem sum_chainsInIoo_Icc {M : Type*} [AddCommMonoid M] (hP : IsGraded α) {s u : α}
    [Fact (s ≤ u)] [LocallyFiniteOrder (Set.Icc s u)] (F : Finset ℕ → M) :
    ∑ c ∈ chainsInIoo (⊥ : Set.Icc s u) ⊤, F (c.image posetRank) =
      ∑ c ∈ chainsInIoo s u, F (c.image fun y => posetRank y - posetRank s) := by
  classical
  have hrk := (hP.isGradedOfRank_Icc_posetRank_sub (Fact.out : s ≤ u)).2
  refine sum_nbij' (fun c => c.map (Function.Embedding.subtype _))
    (fun c => c.subtype (· ∈ Set.Icc s u)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hcs, hch⟩ := mem_chainsInIoo.1 hc
    refine mem_chainsInIoo.2 ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
      have := mem_Ioo.1 (hcs hz)
      exact mem_Ioo.2 ⟨this.1, this.2⟩
    · intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, mem_coe] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact hch hx' hy' fun h => hxy (congrArg _ h)
  · intro c hc
    obtain ⟨hcs, hch⟩ := mem_chainsInIoo.1 hc
    refine mem_chainsInIoo.2 ⟨fun y hy => ?_, fun x hx y hy hxy => ?_⟩
    · have := mem_Ioo.1 (hcs (mem_subtype.1 hy))
      exact mem_Ioo.2 ⟨this.1, this.2⟩
    · exact hch (mem_subtype.1 hx) (mem_subtype.1 hy) fun h => hxy (Subtype.ext h)
  · intro c _
    ext x
    simp only [mem_subtype, mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← Subtype.ext hyx]; exact hy, fun hx => ⟨x, hx, rfl⟩⟩
  · intro c hc
    refine subtype_map_of_mem fun x hx => ?_
    have := mem_Ioo.1 ((mem_chainsInIoo.1 hc).1 hx)
    exact ⟨this.1.le, this.2.le⟩
  · intro c _
    congr 1
    ext i
    simp [hrk]

end Interval

/-! ### The `ab`-index through chains -/

section ABIndexChains

variable {β : Type*} [PartialOrder β] [Fintype β] [BoundedOrder β] [LocallyFiniteOrder β]

/-- For `P` graded of rank `n` with `0̂, 1̂`:
`∑_{S ⊆ [n-1]} α_P(S) u_S = ∑_c u_{ρ(c)}`, the sum over the chains `c` of `(0̂,1̂)`. -/
theorem sum_flagF_smul_charMonomial_eq_sum_chainsInIoo {n : ℕ} (hP : IsGradedOfRank β n) :
    ∑ S ∈ (Icc 1 (n - 1)).powerset, (flagF β S : ℤ) • charMonomial n S =
      ∑ c ∈ chainsInIoo (⊥ : β) ⊤, charMonomial n (c.image posetRank) := by
  classical
  obtain ⟨-, hG, hmax⟩ := isGradedOfRank_iff.1 hP
  have htop : posetRank (⊤ : β) = n := hmax ⊤ isMax_top
  have hbot : posetRank (⊥ : β) = 0 := posetRank_eq_zero_of_isMin isMin_bot
  have hmono := hG.posetRank_strictMono
  rw [← sum_fiberwise_of_maps_to (s := chainsInIoo (⊥ : β) ⊤) (t := (Icc 1 (n - 1)).powerset)
    (g := fun c => c.image posetRank)]
  · refine sum_congr rfl fun S hS => ?_
    rw [flagF_eq_card_chains_of_subset_Icc hP (mem_powerset.1 hS),
      sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2], sum_const, natCast_zsmul]
    congr 2
    ext c
    simp only [mem_filter, mem_chainsInIoo, mem_univ, true_and]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨fun y hy => ?_, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hyS : posetRank y ∈ S := h2 ▸ mem_image_of_mem _ hy
    have := mem_Icc.1 (mem_powerset.1 hS hyS)
    refine mem_Ioo.2 ⟨bot_lt_iff_ne_bot.2 ?_, lt_top_iff_ne_top.2 ?_⟩ <;> rintro rfl <;> omega
  · intro c hc
    refine mem_powerset.2 fun r hr => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hr
    have := mem_Ioo.1 ((mem_chainsInIoo.1 hc).1 hy)
    have h1 := hmono this.1
    have h2 := hmono this.2
    rw [mem_Icc]
    omega

end ABIndexChains

/-! ### Products along chains -/

section ChainProducts

variable {α : Type*} [PartialOrder α]

/-- The product `p^{ℓ(t₀,t₁)-1} q p^{ℓ(t₁,t₂)-1} q ⋯ q p^{ℓ(t_{k-1},t_k)-1}` along a sequence
`t₀, …, t_k`. -/
noncomputable def chainProd (p q : FreeAlgebra ℤ ABLetter) {k : ℕ} (f : Fin (k + 1) → α) :
    FreeAlgebra ℤ ABLetter :=
  (List.ofFn fun i : Fin k =>
    p ^ (intervalLength (f i.castSucc) (f i.succ) - 1) * (if (i : ℕ) + 1 < k then q else 1)).prod

/-- Appending `u` to a sequence `g` of length `j + 1 ≥ 2` multiplies `chainProd` on the right by
`q * p ^ (ℓ(g_j, u) - 1)`. -/
theorem chainProd_snoc (p q : FreeAlgebra ℤ ABLetter) {j : ℕ} (hj : 1 ≤ j)
    (g : Fin (j + 1) → α) (u : α) :
    chainProd p q (Fin.snoc g u : Fin (j + 2) → α) =
      chainProd p q g * q * p ^ (intervalLength (g (Fin.last j)) u - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  unfold chainProd
  rw [List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat,
    List.ofFn_succ', List.prod_concat]
  have h1 : ∀ i : Fin m, (i : ℕ) + 1 < m + 1 + 1 := fun i => by omega
  have h2 : ∀ i : Fin m, (i : ℕ) + 1 < m + 1 := fun i => by omega
  simp only [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last, Fin.val_castSucc,
    Fin.val_last, h1, h2, if_true, lt_add_iff_pos_right, Nat.lt_irrefl, if_false, mul_one,
    zero_lt_one]
  simp only [mul_assoc]

open Classical in
/-- The sequences `s = t₀ < t₁ < ⋯ < t_k = u`. -/
noncomputable def chainTuples [Fintype α] (k : ℕ) (s u : α) : Finset (Fin (k + 1) → α) :=
  (univ : Finset (Fin (k + 1) → α)).filter
    fun f => StrictMono f ∧ f 0 = s ∧ f (Fin.last k) = u

/-- `f ∈ chainTuples k s u` iff `f` is strictly monotone with `f 0 = s` and `f k = u`. -/
theorem mem_chainTuples [Fintype α] {k : ℕ} {s u : α} {f : Fin (k + 1) → α} :
    f ∈ chainTuples k s u ↔ StrictMono f ∧ f 0 = s ∧ f (Fin.last k) = u := by
  simp [chainTuples]

/-- Ranks rise at least by one along a strict chain. -/
theorem posetRank_add_le_of_strictMono (hP : IsGraded α) {k : ℕ} {f : Fin (k + 1) → α}
    (hf : StrictMono f) (i : Fin (k + 1)) : posetRank (f 0) + i ≤ posetRank (f i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have := hP.posetRank_strictMono (hf (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ]
    omega

/-- The sum of `chainProd` over the chains `s = t₀ < ⋯ < t_k = u`, `1 ≤ k ≤ n`. -/
noncomputable def chainProdSum [Fintype α] (p q : FreeAlgebra ℤ ABLetter) (n : ℕ) (s u : α) :
    FreeAlgebra ℤ ABLetter :=
  ∑ k ∈ Icc 1 n, ∑ f ∈ chainTuples k s u, chainProd p q f

variable [Fintype α] [LocallyFiniteOrder α]

/-- Splitting a chain `s = t₀ < ⋯ < t_{j+1} = u` at `t_j` writes the sum of `chainProd` over
such chains as `∑_{t ∈ (s,u)} (∑_{s = t₀ < ⋯ < t_j = t} chainProd) * q * p ^ (ℓ(t,u) - 1)`. -/
theorem sum_chainTuples_succ (p q : FreeAlgebra ℤ ABLetter) {j : ℕ} (hj : 1 ≤ j) (s u : α) :
    ∑ f ∈ chainTuples (j + 1) s u, chainProd p q f =
      ∑ t ∈ Ioo s u, (∑ g ∈ chainTuples j s t, chainProd p q g) * q *
        p ^ (intervalLength t u - 1) := by
  simp_rw [sum_mul]
  rw [sum_sigma']
  refine sum_bij' (fun f _ => (⟨f (Fin.last j).castSucc, Fin.init f⟩ : Σ _ : α, Fin (j + 1) → α))
    (fun x _ => (Fin.snoc x.2 u : Fin (j + 2) → α)) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hf, h0, h1⟩ := mem_chainTuples.1 hf
    simp only [mem_sigma, mem_Ioo, mem_chainTuples]
    refine ⟨⟨?_, ?_⟩, fun a b hab => hf (Fin.castSucc_lt_castSucc_iff.2 hab), ?_, rfl⟩
    · rw [← h0]
      exact hf (by simp [Fin.lt_def]; omega)
    · rw [← h1]
      exact hf (Fin.castSucc_lt_last _)
    · simpa [Fin.init] using h0
  · rintro ⟨t, g⟩ hg
    simp only [mem_sigma, mem_Ioo, mem_chainTuples] at hg
    obtain ⟨⟨hst, htu⟩, hg, h0, h1⟩ := hg
    refine mem_chainTuples.2 ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, by simpa using h0,
      by simp⟩
    induction i using Fin.lastCases with
    | last => simpa [h1] using htu
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hg (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  · intro f hf
    obtain ⟨-, -, h1⟩ := mem_chainTuples.1 hf
    simp only
    rw [← h1]
    exact Fin.snoc_init_self f
  · rintro ⟨t, g⟩ hg
    simp only [mem_sigma, mem_chainTuples] at hg
    simp [Fin.init_snoc, hg.2.2.2]
  · intro f hf
    obtain ⟨-, -, h1⟩ := mem_chainTuples.1 hf
    subst h1
    have := chainProd_snoc p q hj (Fin.init f) (f (Fin.last (j + 1)))
    rw [Fin.snoc_init_self] at this
    exact this

omit [LocallyFiniteOrder α] in
/-- The only chain `s = t₀ < t₁ = u` of length one contributes `p ^ (ℓ(s,u) - 1)`. -/
theorem sum_chainTuples_one (p q : FreeAlgebra ℤ ABLetter) {s u : α} (hsu : s < u) :
    ∑ f ∈ chainTuples 1 s u, chainProd p q f = p ^ (intervalLength s u - 1) := by
  have : chainTuples 1 s u = {![s, u]} := by
    ext f
    simp only [mem_chainTuples, mem_singleton]
    constructor
    · rintro ⟨-, h0, h1⟩
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    · rintro rfl
      refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, rfl, rfl⟩
      fin_cases i
      simpa using hsu
  rw [this, sum_singleton]
  simp [chainProd]

/-- `C(s,u) = p^{ℓ(s,u)-1} + ∑_{t ∈ (s,u)} C(s,t) q p^{ℓ(t,u)-1}` for the chain sums of a graded
poset of rank `n`. -/
theorem chainProdSum_eq {n : ℕ} (hP : IsGradedOfRank α n) (p q : FreeAlgebra ℤ ABLetter)
    {s u : α} (hsu : s < u) :
    chainProdSum p q n s u = p ^ (intervalLength s u - 1) +
      ∑ t ∈ Ioo s u, chainProdSum p q n s t * q * p ^ (intervalLength t u - 1) := by
  obtain ⟨-, hG, -⟩ := isGradedOfRank_iff.1 hP
  have hle : ∀ x : α, posetRank x ≤ n := (posetRank_spec_of_isGradedOfRank hP).2.2
  have hmono := hG.posetRank_strictMono
  have hn : 1 ≤ n := by
    have := hmono hsu
    have := hle u
    omega
  have hC : ∀ t, t < u → chainTuples n s t = ∅ := by
    intro t htu
    ext f
    simp only [mem_chainTuples, notMem_empty, iff_false]
    rintro ⟨hf, h0, h1⟩
    have := posetRank_add_le_of_strictMono hG hf (Fin.last n)
    rw [h0, h1, Fin.val_last] at this
    have := hmono htu
    have := hle u
    omega
  rw [chainProdSum, ← insert_Icc_add_one_left_eq_Icc hn, sum_insert (by simp),
    sum_chainTuples_one p q hsu]
  congr 1
  rw [show Icc (1 + 1) n = (Icc 1 (n - 1)).map (addRightEmbedding 1) by
    rw [map_add_right_Icc, Nat.sub_add_cancel hn], sum_map]
  refine Eq.trans (sum_congr rfl fun j hj => sum_chainTuples_succ p q (mem_Icc.1 hj).1 s u) ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [chainProdSum, ← sum_mul, ← sum_mul]
  congr 2
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.sub_le n 1)) fun k hk hk' => ?_
  obtain rfl : k = n := by
    rw [mem_Icc] at hk hk'
    omega
  rw [hC t (mem_Ioo.1 ht).2, sum_empty]

/-- The chain sums `chainWordSum` (over sets) and `chainProdSum` (over sequences) agree. -/
theorem chainWordSum_eq_chainProdSum {n : ℕ} (hP : IsGradedOfRank α n)
    (p q : FreeAlgebra ℤ ABLetter) {s u : α} (hsu : s < u) :
    chainWordSum p q s u = chainProdSum p q n s u := by
  obtain ⟨-, hG, -⟩ := isGradedOfRank_iff.1 hP
  induction u using WellFoundedLT.induction with
  | _ u ih =>
    rw [chainWordSum_eq hG p q s u, chainProdSum_eq hP p q hsu,
      intervalLength_eq_posetRank_sub hG hsu.le]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_Ioo.1 ht
    rw [ih t ht'.2 ht'.1, intervalLength_eq_posetRank_sub hG ht'.2.le]

end ChainProducts

end EnumerativeCombinatorics
