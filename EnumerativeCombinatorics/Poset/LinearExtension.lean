/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Poset.Lattice.Distributive

/-!
# Chains in distributive lattices (Section 3.5)

Propositions 3.5.1 and 3.5.2 of Stanley, *Enumerative Combinatorics* Vol. 1, counting
order-preserving maps from a finite poset `P` into the chain `m` by multichains and chains of
`J(P)`, and the consequence that `e(P)` is the number of maximal chains of `J(P)`.

## Main statements

* `numOrderPreservingMaps_eq_multichainCount`: Proposition 3.5.1, (a) = (b).
* `numOrderPreservingMaps_eq_card_lowerSet_prod`: Proposition 3.5.1, (a) = (c).
* `numSurjOrderPreservingMaps_eq_chainCount`: Proposition 3.5.2.
* `numLinearExtensions_eq_numMaxChains_lowerSet`: `e(P)` is the number of maximal chains of
  `J(P)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

variable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

open Finset in
/-- A downward-closed predicate on `Fin n` holds exactly below the number of elements
satisfying it. -/
theorem iff_val_lt_card_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p j → p i) (j : Fin n) : p j ↔ (j : ℕ) < #{i | p i} := by
  constructor
  · intro h
    have hsub : Finset.Iic j ⊆ ({i | p i} : Finset (Fin n)) := fun i hi => by
      simpa using hp i j (Finset.mem_Iic.1 hi) h
    have := Finset.card_le_card hsub
    simp only [Fin.card_Iic] at this
    omega
  · intro h
    by_contra h'
    have hsub : ({i | p i} : Finset (Fin n)) ⊆ Finset.Iio j := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Iio]
      by_contra hc
      exact h' (hp _ _ (not_lt.1 hc) hi)
    have := Finset.card_le_card hsub
    simp only [Fin.card_Iio] at this
    omega

open Finset in
/-- The number of elements of `Fin n` below `k`. -/
theorem card_filter_fin_val_lt (n k : ℕ) : #{i : Fin n | (i : ℕ) < k} = min k n := by
  by_cases hk : k < n
  · have : ({i : Fin n | (i : ℕ) < k} : Finset (Fin n)) = Finset.Iio ⟨k, hk⟩ := by
      ext i
      simp [Fin.lt_def]
    rw [this, Fin.card_Iio]
    dsimp only
    omega
  · have : ({i : Fin n | (i : ℕ) < k} : Finset (Fin n)) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [this, Finset.card_univ, Fintype.card_fin]
    omega

open Finset Classical in
/-- Order-preserving maps `P → m` correspond to multichains `⊥ = I₀ ≤ ⋯ ≤ I_m = ⊤` in `J(P)`,
via `I_i = {x | σ x < i}`. -/
noncomputable def monotoneEquivMultichain (m : ℕ) :
    {f : α → Fin m // Monotone f} ≃
      {g : Fin (m + 1) → LowerSet α // Monotone g ∧ g 0 = ⊥ ∧ g (Fin.last m) = ⊤} where
  toFun f := ⟨fun i => ⟨{x | (f.1 x : ℕ) < i}, fun a b hba ha =>
      lt_of_le_of_lt (Fin.le_iff_val_le_val.1 (f.2 hba)) ha⟩,
    fun i j hij x hx => lt_of_lt_of_le hx (Fin.le_iff_val_le_val.1 hij),
    by ext x; simp, by ext x; simp⟩
  invFun g := ⟨fun x => ⟨#{i : Fin (m + 1) | x ∉ g.1 i} - 1, by
      have h0 : (0 : Fin (m + 1)) ∈ ({i : Fin (m + 1) | x ∉ g.1 i} : Finset _) := by
        simp [g.2.2.1]
      have hsub : ({i : Fin (m + 1) | x ∉ g.1 i} : Finset _) ⊆ Finset.univ.erase (Fin.last m) :=
        fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          rintro rfl
          simp [g.2.2.2] at hi
      have h1 := Finset.card_pos.2 ⟨_, h0⟩
      have h2 := Finset.card_le_card hsub
      simp only [Finset.mem_univ, Finset.card_erase_of_mem, Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel] at h2
      omega⟩, fun x y hxy => by
      simp only [Fin.mk_le_mk]
      refine Nat.sub_le_sub_right (Finset.card_le_card fun i hi => ?_) 1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun hy => hi ((g.1 i).lower hxy hy)⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    apply Fin.ext
    dsimp only
    rw [Finset.filter_congr (q := fun i : Fin (m + 1) => (i : ℕ) < f.1 x + 1) fun i _ => by
      change ¬ ((f.1 x : ℕ) < i) ↔ _
      omega, card_filter_fin_val_lt]
    omega
  right_inv g := by
    apply Subtype.ext
    funext i
    ext x
    change #{j : Fin (m + 1) | x ∉ g.1 j} - 1 < (i : ℕ) ↔ x ∈ g.1 i
    have key := iff_val_lt_card_filter (fun i => x ∉ g.1 i)
      (fun i j hij hj hi => hj (g.2.1 hij hi)) i
    have h0 : (0 : Fin (m + 1)) ∈ ({i : Fin (m + 1) | x ∉ g.1 i} : Finset _) := by
      simp [g.2.2.1]
    have h1 := Finset.card_pos.2 ⟨_, h0⟩
    constructor
    · intro h
      by_contra hx
      have := key.1 hx
      omega
    · intro hx
      have : ¬ (i : ℕ) < #{i : Fin (m + 1) | x ∉ g.1 i} := fun h => key.2 h hx
      omega

/-- **Proposition 3.5.1**, (a) = (b) (p. 295). The number of order-preserving maps `σ : P → m`
equals the number of multichains `0̂ = I₀ ≤ I₁ ≤ ⋯ ≤ I_m = 1̂` of length `m` in `J(P)`. -/
@[enumerative_combinatorics "prop_3_5_1a"]
theorem numOrderPreservingMaps_eq_multichainCount (m : ℕ) :
    numOrderPreservingMaps α m = multichainCount (⊥ : LowerSet α) ⊤ m := by
  rw [numOrderPreservingMaps, multichainCount, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (monotoneEquivMultichain α m)

open Finset Classical in
/-- Order-preserving maps `P → n + 1` correspond to order ideals of `P × n`, via
`σ ↦ {(x, j) | j + σ x < n}`. -/
noncomputable def monotoneEquivLowerSetProd (n : ℕ) :
    {f : α → Fin (n + 1) // Monotone f} ≃ LowerSet (α × Fin n) where
  toFun f := ⟨{p | (p.2 : ℕ) + f.1 p.1 < n}, fun a b hba ha => by
    have h1 := Fin.le_iff_val_le_val.1 (f.2 hba.1)
    have h2 := Fin.le_iff_val_le_val.1 hba.2
    simp only [Set.mem_ofPred_eq] at ha ⊢
    omega⟩
  invFun L := ⟨fun x => ⟨n - #{j : Fin n | (x, j) ∈ L}, by omega⟩, fun x y hxy => by
    simp only [Fin.mk_le_mk]
    refine Nat.sub_le_sub_left (Finset.card_le_card fun j hj => ?_) n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact L.lower (show (x, j) ≤ (y, j) from ⟨hxy, le_rfl⟩) hj⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    apply Fin.ext
    dsimp only
    rw [Finset.filter_congr (q := fun j : Fin n => (j : ℕ) < n - f.1 x) fun j _ => by
      change (j : ℕ) + f.1 x < n ↔ _
      omega, card_filter_fin_val_lt]
    omega
  right_inv L := by
    ext ⟨x, j⟩
    change (j : ℕ) + (n - #{i : Fin n | (x, i) ∈ L}) < n ↔ (x, j) ∈ L
    have key := iff_val_lt_card_filter (fun i => (x, i) ∈ L)
      (fun i k hik hk => L.lower (show (x, i) ≤ (x, k) from ⟨le_rfl, hik⟩) hk) j
    have hle : #{i : Fin n | (x, i) ∈ L} ≤ n := by
      simpa using Finset.card_le_univ (({i : Fin n | (x, i) ∈ L} : Finset (Fin n)))
    rw [key]
    omega

/-- **Proposition 3.5.1**, (a) = (c) (p. 295). For `m ≥ 1`, the number of order-preserving maps
`σ : P → m` equals the number of order ideals of `P × (m - 1)`. -/
@[enumerative_combinatorics "prop_3_5_1b"]
theorem numOrderPreservingMaps_eq_card_lowerSet_prod {m : ℕ} (hm : 1 ≤ m) :
    numOrderPreservingMaps α m = Fintype.card (LowerSet (α × Fin (m - 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [numOrderPreservingMaps, ← Fintype.card_subtype, Nat.add_sub_cancel]
  exact Fintype.card_congr (monotoneEquivLowerSetProd α n)

section SurjChain

variable {α}

omit [Fintype α] [DecidableEq α] [DecidableLE α]

/-- The order ideal `I_i = σ⁻¹{0, …, i - 1}` of `P` attached to a monotone `σ : P → m`. -/
def surjChainLowerSet {m : ℕ} {f : α → Fin m} (hf : Monotone f) (i : Fin (m + 1)) :
    LowerSet α :=
  ⟨{x | (f x : ℕ) < i}, fun _ _ hba ha => (Fin.le_iff_val_le_val.mp (hf hba)).trans_lt ha⟩

/-- An element `x` lies in `I_i` iff `σ x < i`. -/
@[simp]
theorem mem_surjChainLowerSet {m : ℕ} {f : α → Fin m} (hf : Monotone f) (i : Fin (m + 1))
    (x : α) : x ∈ surjChainLowerSet hf i ↔ (f x : ℕ) < i := Iff.rfl

/-- For order ideals, `s < t` iff `s ≤ t` and some element of `t` is not in `s`. -/
theorem strictChain_lowerSet_lt_iff {s t : LowerSet α} :
    s < t ↔ s ≤ t ∧ ∃ x ∈ t, x ∉ s := by
  rw [← LowerSet.coe_ssubset_coe, ← LowerSet.coe_subset_coe]
  exact ⟨fun h => ⟨h.subset, (Set.ssubset_iff_of_subset h.subset).mp h⟩,
    fun h => (Set.ssubset_iff_of_subset h.1).mpr h.2⟩

/-- For a surjective monotone `σ : P → m`, the order ideals `I_i` are strictly
increasing in `i`. -/
theorem strictMono_surjChainLowerSet {m : ℕ} {f : α → Fin m} (hf : Monotone f)
    (hs : Function.Surjective f) : StrictMono (surjChainLowerSet hf) := by
  intro i j hij
  rw [strictChain_lowerSet_lt_iff]
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [SetLike.mem_coe, mem_surjChainLowerSet] at hx ⊢
    exact hx.trans hij
  · obtain ⟨x, hx⟩ := hs ⟨i, by have := j.isLt; omega⟩
    exact ⟨x, by simp [hx, hij], by simp [hx]⟩

open Classical in
/-- The number of indices `j` with `x ∉ g j`; for a chain `g` of order ideals from `⊥` to `⊤`,
this is one more than the value at `x` of the corresponding order-preserving map. -/
noncomputable def strictChainIndex {m : ℕ} (g : Fin (m + 1) → LowerSet α) (x : α) : ℕ :=
  (Finset.univ.filter fun j => x ∉ g j).card

/-- For a monotone `g`, `x ∈ g i` iff the number of indices `j` with `x ∉ g j` is at most `i`. -/
theorem strictChain_mem_iff_index_le {m : ℕ} {g : Fin (m + 1) → LowerSet α} (hg : Monotone g)
    (x : α) (i : Fin (m + 1)) : x ∈ g i ↔ strictChainIndex g x ≤ (i : ℕ) := by
  classical
  unfold strictChainIndex
  constructor
  · intro hx
    rw [← Fin.card_Iio]
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_Iio]
    by_contra h
    exact hj (hg (not_lt.mp h) hx)
  · intro hcard
    by_contra hx
    have : (Finset.Iic i).card ≤ (Finset.univ.filter fun j => x ∉ g j).card := by
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hj' => hx (hg (Finset.mem_Iic.mp hj) hj')
    rw [Fin.card_Iic] at this
    omega

/-- `strictChainIndex g` is monotone: if `y ≤ x`, then
`strictChainIndex g y ≤ strictChainIndex g x`. -/
theorem strictChainIndex_mono {m : ℕ} (g : Fin (m + 1) → LowerSet α) {x y : α} (hyx : y ≤ x) :
    strictChainIndex g y ≤ strictChainIndex g x := by
  classical
  unfold strictChainIndex
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact fun hx => hj ((g j).lower hyx hx)

end SurjChain

/-- **Proposition 3.5.2** (p. 295). The number of surjective order-preserving maps `σ : P → m`
equals the number of chains `0̂ = I₀ < I₁ < ⋯ < I_m = 1̂` of length `m` in `J(P)`. -/
@[enumerative_combinatorics "prop_3_5_2"]
theorem numSurjOrderPreservingMaps_eq_chainCount (m : ℕ) :
    numSurjOrderPreservingMaps α m = chainCount (⊥ : LowerSet α) ⊤ m := by
  classical
  rw [numSurjOrderPreservingMaps, chainCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective
    (fun f => ⟨surjChainLowerSet f.2.1, strictMono_surjChainLowerSet f.2.1 f.2.2,
      SetLike.ext fun x => by simp, SetLike.ext fun x => by simp⟩) ⟨?_, ?_⟩
  · rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h
    have h' : ∀ i x, x ∈ surjChainLowerSet hf₁.1 i ↔ x ∈ surjChainLowerSet hf₂.1 i := fun i x =>
      by rw [show surjChainLowerSet hf₁.1 = surjChainLowerSet hf₂.1 from congrArg Subtype.val h]
    refine Subtype.ext (funext fun x => Fin.ext ?_)
    change (f₁ x : ℕ) = f₂ x
    have h₁ := h' ⟨f₁ x + 1, by omega⟩ x
    have h₂ := h' ⟨f₂ x + 1, by omega⟩ x
    simp only [mem_surjChainLowerSet] at h₁ h₂
    omega
  · rintro ⟨g, hg, hg0, hgl⟩
    have key := strictChain_mem_iff_index_le hg.monotone
    have h1 : ∀ x, 1 ≤ strictChainIndex g x := fun x => by
      by_contra h
      have := (key x 0).mpr (by simp only [Fin.val_zero]; omega)
      simp [hg0] at this
    have hm : ∀ x, strictChainIndex g x ≤ m := fun x => by
      simpa using (key x (Fin.last m)).mp (by simp [hgl])
    let f : α → Fin m := fun x => ⟨strictChainIndex g x - 1, Nat.sub_one_lt_of_le (h1 x) (hm x)⟩
    have hfm : Monotone f := fun y x hyx => by
      rw [Fin.le_iff_val_le_val]
      exact Nat.sub_le_sub_right (strictChainIndex_mono g hyx) 1
    have hfs : Function.Surjective f := fun k => by
      obtain ⟨-, x, hx, hx'⟩ := strictChain_lowerSet_lt_iff.mp
        (hg (show (⟨k, by omega⟩ : Fin (m + 1)) < ⟨k + 1, by omega⟩ from
          Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
      refine ⟨x, Fin.ext ?_⟩
      have h2 : strictChainIndex g x ≤ k + 1 := (key x _).mp hx
      have h3 : ¬ strictChainIndex g x ≤ k := mt (key x ⟨k, by omega⟩).mpr hx'
      change strictChainIndex g x - 1 = k
      omega
    refine ⟨⟨f, hfm, hfs⟩, Subtype.ext (funext fun i => SetLike.ext fun x => ?_)⟩
    simp only [mem_surjChainLowerSet, f, key x i]
    have := h1 x
    omega

section MaxChainLowerSet

variable {α}

omit [Fintype α] [DecidableEq α] [DecidableLE α]

variable [Finite α]

/-- If `I ≤ J` are order ideals and `J` has at most as many elements as `I`, then `I = J`. -/
theorem maxChainLowerSet_eq_of_le_of_ncard_le {I J : LowerSet α} (h : I ≤ J)
    (hc : (J : Set α).ncard ≤ (I : Set α).ncard) : I = J :=
  SetLike.coe_injective (Set.eq_of_subset_of_ncard_le (LowerSet.coe_subset_coe.mpr h) hc
    (Set.toFinite _))

/-- If `I < J` are order ideals, then `I` has fewer elements than `J`. -/
theorem maxChainLowerSet_ncard_lt {I J : LowerSet α} (h : I < J) :
    (I : Set α).ncard < (J : Set α).ncard :=
  Set.ncard_lt_ncard (LowerSet.coe_ssubset_coe.mpr h) (Set.toFinite _)

omit [Finite α] in
/-- An order ideal of `P` has at most `|P|` elements. -/
theorem maxChainLowerSet_ncard_le_card [Fintype α] (I : LowerSet α) :
    (I : Set α).ncard ≤ Fintype.card α := by
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard (Set.subset_univ (I : Set α))

omit [Finite α] in
/-- The order ideal `⊤` of `P` has exactly `|P|` elements. -/
theorem maxChainLowerSet_ncard_top [Fintype α] :
    ((⊤ : LowerSet α) : Set α).ncard = Fintype.card α := by
  simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Two members of a chain of order ideals with the same number of elements are equal. -/
theorem maxChainLowerSet_eq_of_ncard_eq {C : Set (LowerSet α)} (hC : IsChain (· ≤ ·) C)
    {I J : LowerSet α} (hI : I ∈ C) (hJ : J ∈ C) (h : (I : Set α).ncard = (J : Set α).ncard) :
    I = J := by
  rcases hC.total hI hJ with hle | hle
  · exact maxChainLowerSet_eq_of_le_of_ncard_le hle h.ge
  · exact (maxChainLowerSet_eq_of_le_of_ncard_le hle h.le).symm

/-- A family of members of a chain of order ideals whose `i`-th member has `i` elements is
strictly increasing. -/
theorem strictMono_of_isChain_of_ncard_eq {n : ℕ} {C : Set (LowerSet α)}
    (hC : IsChain (· ≤ ·) C) {g : Fin n → LowerSet α} (hgC : ∀ i, g i ∈ C)
    (hgc : ∀ i, (g i : Set α).ncard = i) : StrictMono g := fun i j hij => by
  rcases hC.total (hgC i) (hgC j) with h | h
  · refine lt_of_le_of_ne h fun e => ?_
    have := hgc i
    rw [e, hgc j] at this
    exact hij.ne (Fin.ext this.symm)
  · have := Set.ncard_le_ncard (LowerSet.coe_subset_coe.mpr h) (Set.toFinite _)
    rw [hgc i, hgc j] at this
    exact absurd hij (not_lt.mpr (Fin.le_iff_val_le_val.mpr this))

/-- If `I < B` are order ideals, some order ideal `I < K ≤ B` has exactly one more element than
`I`. -/
theorem maxChainLowerSet_exists_ncard_succ {I B : LowerSet α} (h : I < B) :
    ∃ K : LowerSet α, I < K ∧ K ≤ B ∧ (K : Set α).ncard = (I : Set α).ncard + 1 := by
  obtain ⟨-, y, hyB, hyI⟩ := strictChain_lowerSet_lt_iff.mp h
  obtain ⟨x, hx⟩ := (Set.toFinite ((B : Set α) \ I)).exists_minimal ⟨y, hyB, hyI⟩
  have hxB : x ∈ B := hx.prop.1
  have hxI : x ∉ I := hx.prop.2
  have hK : ((I ⊔ LowerSet.Iic x : LowerSet α) : Set α) = insert x (I : Set α) := by
    rw [LowerSet.coe_sup, LowerSet.coe_Iic]
    ext z
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_insert_iff, SetLike.mem_coe]
    constructor
    · rintro (hz | hz)
      · exact Or.inr hz
      · by_cases hzI : z ∈ I
        · exact Or.inr hzI
        · exact Or.inl (le_antisymm hz (hx.2 ⟨B.lower hz hxB, hzI⟩ hz))
    · rintro (rfl | hz)
      exacts [Or.inr le_rfl, Or.inl hz]
  refine ⟨I ⊔ LowerSet.Iic x, ?_, sup_le h.le ?_, ?_⟩
  · rw [← LowerSet.coe_ssubset_coe, hK]
    exact Set.ssubset_insert hxI
  · rw [← LowerSet.coe_subset_coe, LowerSet.coe_Iic]
    exact fun z hz => B.lower hz hxB
  · rw [hK, Set.ncard_insert_of_notMem hxI (Set.toFinite _)]

omit [Finite α] in
/-- A maximal chain of `J(P)` has a member with exactly `k` elements for each `k ≤ |P|`. -/
theorem maxChainLowerSet_exists_ncard_eq [Fintype α] {C : Set (LowerSet α)}
    (hC : IsMaxChain (· ≤ ·) C) :
    ∀ k ≤ Fintype.card α, ∃ I ∈ C, (I : Set α).ncard = k := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨⊥, hC.bot_mem, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨I, hIC, hIk⟩ := ih (by omega)
    have hne : {J ∈ C | I < J}.Nonempty := ⟨⊤, hC.top_mem, le_top.lt_of_ne fun h => by
      rw [h, maxChainLowerSet_ncard_top] at hIk
      omega⟩
    obtain ⟨B, ⟨hBC, hIB⟩, hBmin⟩ := Set.exists_min_image _
      (fun J : LowerSet α => (J : Set α).ncard) (Set.toFinite _) hne
    obtain ⟨K, hIK, hKB, hKc⟩ := maxChainLowerSet_exists_ncard_succ hIB
    refine ⟨K, ?_, by omega⟩
    have hchain : IsChain (· ≤ ·) (insert K C) := hC.1.insert fun J hJ _ => by
      rcases hC.1.total hJ hIC with hJI | hIJ
      · exact Or.inr (hJI.trans hIK.le)
      · rcases eq_or_lt_of_le hIJ with rfl | hIJ'
        · exact Or.inr hIK.le
        · left
          rcases hC.1.total hBC hJ with hBJ | hJB
          · exact hKB.trans hBJ
          · rcases eq_or_lt_of_le hJB with rfl | hJB'
            · exact hKB
            · exact absurd (hBmin J ⟨hJ, hIJ'⟩) (not_le.mpr (maxChainLowerSet_ncard_lt hJB'))
    rw [hC.2 hchain (Set.subset_insert _ _)]
    exact Set.mem_insert K C

/-- In a strictly increasing chain `g` of order ideals, `g (i + d)` has at least `d` more
elements than `g i`. -/
theorem strictChainLowerSet_ncard_add_le {n : ℕ} {g : Fin (n + 1) → LowerSet α}
    (hg : StrictMono g) : ∀ d i (h : i + d < n + 1),
      (g ⟨i, by omega⟩ : Set α).ncard + d ≤ (g ⟨i + d, h⟩ : Set α).ncard := by
  intro d
  induction d with
  | zero => intro i h; simp
  | succ d ih =>
    intro i h
    have h1 := ih i (by omega)
    have h2 := maxChainLowerSet_ncard_lt (hg (show (⟨i + d, by omega⟩ : Fin (n + 1)) <
      ⟨i + (d + 1), h⟩ from Fin.mk_lt_mk.mpr (by omega)))
    omega

omit [Finite α] in
/-- In a chain `⊥ = I₀ < I₁ < ⋯ < I_p = ⊤` of order ideals of `P`, with `p = |P|`, the ideal
`I_i` has exactly `i` elements. -/
theorem strictChainLowerSet_ncard_eq [Fintype α] {g : Fin (Fintype.card α + 1) → LowerSet α}
    (hg : StrictMono g) (h0 : g 0 = ⊥) (hl : g (Fin.last _) = ⊤) (i : Fin (Fintype.card α + 1)) :
    (g i : Set α).ncard = i := by
  obtain ⟨i, hi⟩ := i
  have hup := strictChainLowerSet_ncard_add_le hg i 0 (by omega)
  have hdown := strictChainLowerSet_ncard_add_le hg (Fintype.card α - i) i (by omega)
  have e0 : g ⟨0, by omega⟩ = ⊥ := h0
  have el : g ⟨i + (Fintype.card α - i), by omega⟩ = ⊤ := by
    rw [← hl]
    congr 1
    ext
    simp only [Fin.val_last]
    omega
  simp only [zero_add] at hup
  rw [e0] at hup
  rw [el, maxChainLowerSet_ncard_top] at hdown
  simp only [LowerSet.coe_bot, Set.ncard_empty, zero_add] at hup
  change (g ⟨i, hi⟩ : Set α).ncard = i
  omega

omit [Finite α] in
/-- The range of a chain `⊥ = I₀ < I₁ < ⋯ < I_p = ⊤` of order ideals, `p = |P|`, is a maximal
chain of `J(P)`. -/
theorem isMaxChain_range_strictChainLowerSet [Fintype α]
    {g : Fin (Fintype.card α + 1) → LowerSet α} (hg : StrictMono g) (h0 : g 0 = ⊥)
    (hl : g (Fin.last _) = ⊤) :
    IsMaxChain (· ≤ ·) (Set.range g) := by
  have hc := strictChainLowerSet_ncard_eq hg h0 hl
  refine ⟨hg.monotone.isChain_range, fun t ht hsub => hsub.antisymm fun I hI => ?_⟩
  have hk := maxChainLowerSet_ncard_le_card I
  exact ⟨⟨(I : Set α).ncard, by omega⟩,
    maxChainLowerSet_eq_of_ncard_eq ht (hsub ⟨_, rfl⟩) hI (by rw [hc])⟩

end MaxChainLowerSet

/-- The linear extensions of `P` are the surjective order-preserving maps `P → |P|`. -/
theorem numLinearExtensions_eq_numSurjOrderPreservingMaps :
    numLinearExtensions α = numSurjOrderPreservingMaps α (Fintype.card α) := by
  classical
  rw [numLinearExtensions, linearExtensions, numSurjOrderPreservingMaps]
  refine Finset.card_bij (fun σ _ => ⇑σ) ?_ (fun _ _ _ _ h => DFunLike.coe_injective h) ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨hσ, σ.surjective⟩
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hb : Function.Bijective f :=
      (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf.2, by simp⟩
    exact ⟨Equiv.ofBijective f hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1⟩, rfl⟩

/-- The number `e(P)` of linear extensions of `P` equals the number of maximal chains of `J(P)`
(p. 295). -/
@[enumerative_combinatorics "lem_3_5_p295_e_maxchains"]
theorem numLinearExtensions_eq_numMaxChains_lowerSet :
    numLinearExtensions α = numMaxChains (LowerSet α) := by
  classical
  rw [numLinearExtensions_eq_numSurjOrderPreservingMaps,
    numSurjOrderPreservingMaps_eq_chainCount, chainCount, numMaxChains]
  refine Nat.card_eq_of_bijective
    (fun g => ⟨Set.range g.1, isMaxChain_range_strictChainLowerSet g.2.1 g.2.2.1 g.2.2.2⟩)
    ⟨?_, ?_⟩
  · rintro ⟨g₁, hg₁, h0₁, hl₁⟩ ⟨g₂, hg₂, h0₂, hl₂⟩ h
    have hr : Set.range g₁ = Set.range g₂ := congrArg Subtype.val h
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨j, hj⟩ : g₁ i ∈ Set.range g₂ := hr ▸ ⟨i, rfl⟩
    have hji : j = i := Fin.ext (by
      have := strictChainLowerSet_ncard_eq hg₂ h0₂ hl₂ j
      rw [hj, strictChainLowerSet_ncard_eq hg₁ h0₁ hl₁ i] at this
      omega)
    change g₁ i = g₂ i
    rw [← hj, hji]
  · rintro ⟨C, hC⟩
    have hex : ∀ i : Fin (Fintype.card α + 1), ∃ I ∈ C, (I : Set α).ncard = i := fun i =>
      maxChainLowerSet_exists_ncard_eq hC i (by omega)
    choose g hgC hgc using hex
    have hg0 : g 0 = ⊥ :=
      maxChainLowerSet_eq_of_ncard_eq hC.1 (hgC 0) hC.bot_mem (by simp [hgc])
    have hgl : g (Fin.last _) = ⊤ :=
      maxChainLowerSet_eq_of_ncard_eq hC.1 (hgC _) hC.top_mem
        (by rw [hgc, maxChainLowerSet_ncard_top, Fin.val_last])
    refine ⟨⟨g, strictMono_of_isChain_of_ncard_eq hC.1 hgC hgc, hg0, hgl⟩,
      Subtype.ext (Set.ext fun I => ⟨?_, fun hI => ?_⟩)⟩
    · rintro ⟨i, rfl⟩
      exact hgC i
    · have hk := maxChainLowerSet_ncard_le_card I
      exact ⟨⟨(I : Set α).ncard, by omega⟩,
        maxChainLowerSet_eq_of_ncard_eq hC.1 (hgC _) hI (hgc _)⟩

end EnumerativeCombinatorics
