/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Attr
public import EnumerativeCombinatorics.Poset.Basic

/-!
# Graded posets and the rank function (Sections 3.1-3.5)

The rank function of a graded poset (Stanley, *Enumerative Combinatorics* Vol. 1, p. 281), the
working characterization of "graded of rank `n`", ranks of intervals, the local form of
gradedness for posets with a `0̂`, and the behaviour of gradedness and of the rank-generating
function under products ((3.3), p. 284).

A grading criterion, used in Sections 3.3-3.5 to show that a poset is graded and to compute its
rank function: a function `r` with `r 0̂ = 0` that rises by one along every cover is the rank
function, and a finite bounded poset carrying such a function is graded of rank `r 1̂`.

Chains of a finite graded poset and their rank sets: in a finite graded poset the rank is
injective on chains, a maximal chain meets every rank, and the maximal chains of the rank-selected
subposet `rankSelected α S` are exactly the chains whose set of ranks is `S`.

## Main definitions

* `IsGraded.gradeMinOrder`: the `GradeMinOrder ℕ α` structure of a graded poset, with grade
  `posetRank`.

## Main results

* `posetRank_spec_of_isGradedOfRank`: the rank function of a graded poset of rank `n` vanishes on
  minimal elements, rises by one along covers, and is at most `n`.
* `eq_posetRank_of_isGradedOfRank`: any such function equals `posetRank`.
* `isGradedOfRank_iff`: a finite poset is graded of rank `n` iff it is nonempty, graded, and all
  its maximal elements have rank `n`.
* `intervalLength_eq_posetRank_sub`: in a graded poset, `ℓ(s,t) = ρ(t) - ρ(s)`.
* `isGraded_iff_forall_Iic`: a locally finite poset with `0̂` is graded iff every `[0̂,t]` is.
* `isGradedOfRank_prod`, `rankGenFun_prod`: products of graded posets, and
  `F(P × Q, x) = F(P, x) F(Q, x)`.
* `posetRank_eq_of_covBy`: a function `r` as above is `posetRank` below any element with finite
  down-set.
* `isGradedOfRank_of_covBy`: a finite bounded poset with such an `r` is graded of rank `r ⊤`.
* `rankSel_isMaxChain_iff`: a chain of `rankSelected α S` is maximal iff its set of ranks is `S`.
* `rankSel_eq_bot_or_eq_top`: in a bounded graded poset of rank `n`, an element whose rank is
  not in `[1, n - 1]` is `⊥` or `⊤`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Order

section Rank

variable {α : Type*} [PartialOrder α]

/-- A minimal element has rank `0`. -/
theorem posetRank_eq_zero_of_isMin {s : α} (hs : IsMin s) : posetRank s = 0 := by
  simp [posetRank, Order.height_eq_zero.2 hs]

/-- In a finite poset, every element has finite height. -/
theorem height_ne_top_of_finite {β : Type*} [PartialOrder β] [Finite β] (x : β) :
    height x ≠ ⊤ := by
  have := Fintype.ofFinite β
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card β)) (height_le fun p _ => ?_)
  exact_mod_cast p.length_lt_card.le

/-- In a finite poset, an element has rank `0` iff it is minimal. -/
theorem posetRank_eq_zero_iff [Finite α] {s : α} : posetRank s = 0 ↔ IsMin s := by
  refine ⟨fun h => ?_, posetRank_eq_zero_of_isMin⟩
  rcases ENat.toNat_eq_zero.1 h with h | h
  · exact Order.height_eq_zero.1 h
  · exact absurd h (height_ne_top_of_finite s)

/-- The rank is invariant under order isomorphisms. -/
theorem posetRank_orderIso {β : Type*} [PartialOrder β] (e : α ≃o β) (s : α) :
    posetRank (e s) = posetRank s := by
  simp [posetRank, Order.height_orderIso]

/-- A series of covers from a minimal to a maximal element spans a maximal chain. -/
theorem isMaxChain_range_of_covBy (p : RelSeries {(a, b) : α × α | a ⋖ b}) (h0 : IsMin p.head)
    (hl : IsMax p.last) : IsMaxChain (· ≤ ·) (Set.range p) := by
  have hmono : StrictMono p := Fin.strictMono_iff_lt_succ.2 fun i => (p.step i).lt
  refine ⟨hmono.monotone.isChain_range, fun s hs hsub => hsub.antisymm fun y hy => ?_⟩
  by_contra hyr
  have hcomp : ∀ i, p i ≤ y ∨ y ≤ p i := fun i => hs.total (hsub ⟨i, rfl⟩) hy
  have hne : ∀ i, p i ≠ y := fun i e => hyr ⟨i, e⟩
  have key : ∀ k (hk : k < p.length + 1), p ⟨k, hk⟩ < y := by
    intro k
    induction k with
    | zero =>
      intro hk
      rcases hcomp ⟨0, hk⟩ with h | h
      · exact h.lt_of_ne (hne _)
      · exact (h0 h).lt_of_ne (hne _)
    | succ k ih =>
      intro hk
      have hcov : p ⟨k, by omega⟩ ⋖ p ⟨k + 1, hk⟩ := p.step ⟨k, by omega⟩
      rcases hcomp ⟨k + 1, hk⟩ with h | h
      · exact h.lt_of_ne (hne _)
      · exact absurd (h.lt_of_ne (hne _).symm) (hcov.2 (ih (by omega)))
  exact (key p.length (by omega)).not_ge (hl (key p.length (by omega)).le)

/-- A series of covers has `length + 1` distinct elements. -/
theorem encard_range_of_covBy (p : RelSeries {(a, b) : α × α | a ⋖ b}) :
    (Set.range p).encard = p.length + 1 := by
  have hmono : StrictMono p := Fin.strictMono_iff_lt_succ.2 fun i => (p.step i).lt
  rw [← Set.image_univ, hmono.injective.encard_image, Set.encard_univ]
  simp

/-- In a poset graded of rank `n`, a series of covers from a minimal to a maximal element has
length `n`. -/
theorem length_eq_of_isGradedOfRank {n : ℕ} (hP : IsGradedOfRank α n)
    (p : RelSeries {(a, b) : α × α | a ⋖ b}) (h0 : IsMin p.head) (hl : IsMax p.last) :
    p.length = n := by
  have := hP _ (isMaxChain_range_of_covBy p h0 hl)
  rw [encard_range_of_covBy] at this
  have h : p.length + 1 = n + 1 := by exact_mod_cast this
  omega

/-- In a poset graded of rank `n`, every strictly increasing series has length at most `n`. -/
theorem length_le_of_isGradedOfRank {n : ℕ} (hP : IsGradedOfRank α n) (p : LTSeries α) :
    p.length ≤ n := by
  obtain ⟨M, hM, hsub⟩ := p.strictMono.monotone.isChain_range.exists_maxChain
  have h1 := Set.encard_le_encard hsub
  rw [hP M hM, ← Set.image_univ, p.strictMono.injective.encard_image, Set.encard_univ] at h1
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
  have h : p.length + 1 ≤ n + 1 := by exact_mod_cast h1
  omega

/-- In a finite poset, every element `x` is the top of a series of covers of length
`height x` starting at a minimal element. -/
theorem exists_covBy_series_height [Finite α] (x : α) :
    ∃ p : RelSeries {(a, b) : α × α | a ⋖ b}, IsMin p.head ∧ p.last = x ∧
      (p.length : ℕ∞) = height x := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (height_ne_top_of_finite x)
  obtain ⟨p, hpl, hplen⟩ := exists_series_of_height_eq_coe x hm.symm
  have hh := height_eq_index_of_length_eq_height_last (p := p) (by rw [hpl, hplen, hm])
  refine ⟨⟨p.length, p.toFun, fun i => ⟨p.step i, fun c h1 h2 => ?_⟩⟩, ?_, hpl, ?_⟩
  · have hc := height_ne_top_of_finite c
    have e1 := height_strictMono h1 (lt_top_iff_ne_top.2 (height_ne_top_of_finite _))
    have e2 := height_strictMono h2 (lt_top_iff_ne_top.2 hc)
    rw [hh] at e1 e2
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hc
    rw [← hk] at e1 e2
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_lt] at e1 e2
    omega
  · have h0 := hh 0
    simp only [Fin.val_zero, Nat.cast_zero, Order.height_eq_zero] at h0
    exact h0
  · rw [hplen, hm]

/-- In a finite poset, every element is the bottom of a series of covers ending at a maximal
element. -/
theorem exists_covBy_series_isMax [Finite α] (x : α) :
    ∃ q : RelSeries {(a, b) : α × α | a ⋖ b}, q.head = x ∧ IsMax q.last := by
  induction x using WellFoundedGT.induction with
  | _ x ih =>
    by_cases hx : IsMax x
    · exact ⟨RelSeries.singleton _ x, rfl, hx⟩
    · obtain ⟨y, hy⟩ := exists_covBy_of_wellFoundedLT hx
      obtain ⟨q, hq, hql⟩ := ih y hy.lt
      exact ⟨q.cons x (by rwa [hq]), by simp, by simpa using hql⟩

/-- If `P` is finite and graded of rank `n`, its rank function `ρ` satisfies `ρ(s) = 0` for `s`
minimal, `ρ(t) = ρ(s) + 1` whenever `s ⋖ t`, and `ρ(s) ≤ n` for every `s`. -/
@[enumerative_combinatorics "lem_3_1_p281_rank_spec"]
theorem posetRank_spec_of_isGradedOfRank [Finite α] {n : ℕ} (hP : IsGradedOfRank α n) :
    (∀ s : α, IsMin s → posetRank s = 0) ∧
      (∀ s t : α, s ⋖ t → posetRank t = posetRank s + 1) ∧ ∀ s : α, posetRank s ≤ n := by
  refine ⟨fun _ => posetRank_eq_zero_of_isMin, fun s t hst => ?_, fun s => ?_⟩
  · obtain ⟨p, hp0, hpl, hplen⟩ := exists_covBy_series_height s
    obtain ⟨p', hp'0, hp'l, hp'len⟩ := exists_covBy_series_height t
    obtain ⟨q, hq0, hql⟩ := exists_covBy_series_isMax t
    have h1 := length_eq_of_isGradedOfRank hP
      ((p.snoc t (by rwa [hpl])).smash q (by simp [hq0])) (by simpa using hp0)
      (by simpa using hql)
    have h2 := length_eq_of_isGradedOfRank hP (p'.smash q (by rw [hp'l, hq0]))
      (by simpa using hp'0) (by simpa using hql)
    simp only [RelSeries.smash_length, RelSeries.snoc_length] at h1 h2
    simp only [posetRank, ← hplen, ← hp'len, ENat.toNat_natCast]
    omega
  · have h : height s ≤ n := height_le fun p _ => by
      exact_mod_cast length_le_of_isGradedOfRank hP p
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (height_ne_top_of_finite s)
    rw [← hm] at h
    simp only [posetRank, ← hm, ENat.toNat_natCast]
    exact_mod_cast h

/-- In a finite poset, a function `ρ` rising by one along covers is strictly monotone. -/
theorem strictMono_of_rankFn [Finite α] (ρ : α → ℕ) (h₁ : ∀ s t : α, s ⋖ t → ρ t = ρ s + 1) :
    StrictMono ρ := by
  intro a b hab
  induction b using WellFoundedLT.induction generalizing a with
  | _ b ih =>
    obtain ⟨u, hau, hub⟩ := exists_le_covBy_of_lt hab
    rw [h₁ u b hub]
    rcases hau.eq_or_lt with rfl | hau
    · omega
    · have := ih u hub.lt hau
      omega

/-- In a finite poset, a function `ρ` vanishing on minimal elements and rising by one along
covers is the height function. -/
theorem height_eq_of_rankFn [Finite α] (ρ : α → ℕ) (h₀ : ∀ s : α, IsMin s → ρ s = 0)
    (h₁ : ∀ s t : α, s ⋖ t → ρ t = ρ s + 1) (s : α) : height s = ρ s := by
  induction s using WellFoundedLT.induction with
  | _ s ih =>
    apply le_antisymm
    · rw [height_le_coe_iff]
      intro y hy
      rw [ih y hy]
      exact_mod_cast strictMono_of_rankFn ρ h₁ hy
    · by_cases hs : IsMin s
      · simp [h₀ s hs]
      · obtain ⟨u, hu⟩ := exists_covBy_of_wellFoundedGT hs
        have := height_add_one_le hu.lt
        rw [ih u hu.lt] at this
        rw [h₁ u s hu]
        push_cast
        exact this

/-- The rank function of a finite graded poset is unique: any `ρ : P → ℕ` with `ρ(s) = 0` for `s`
minimal and `ρ(t) = ρ(s) + 1` whenever `s ⋖ t` is `posetRank`. -/
@[enumerative_combinatorics "lem_3_1_p281_rank_unique"]
theorem eq_posetRank_of_isGradedOfRank [Finite α] {n : ℕ} (hP : IsGradedOfRank α n)
    (ρ : α → ℕ) (h₀ : ∀ s : α, IsMin s → ρ s = 0) (h₁ : ∀ s t : α, s ⋖ t → ρ t = ρ s + 1) :
    ρ = posetRank := by
  -- `ρ` and `posetRank` both satisfy the two conditions, so both are the height
  obtain ⟨hr₀, hr₁, -⟩ := posetRank_spec_of_isGradedOfRank hP
  funext s
  exact_mod_cast (height_eq_of_rankFn ρ h₀ h₁ s).symm.trans
    (height_eq_of_rankFn posetRank hr₀ hr₁ s)

/-- An element comparable with every element of a maximal chain lies in it. -/
theorem IsMaxChain.mem_of_forall_comparable {C : Set α} (hC : IsMaxChain (· ≤ ·) C) {y : α}
    (hy : ∀ c ∈ C, c ≤ y ∨ y ≤ c) : y ∈ C := by
  rw [hC.2 (hC.1.insert fun c hc _ => (hy c hc).symm) (Set.subset_insert y C)]
  exact Set.mem_insert y C

/-- In a finite poset, every element lies below a maximal element. -/
theorem exists_le_isMax_of_finite [Finite α] (s : α) : ∃ m, s ≤ m ∧ IsMax m := by
  obtain ⟨m, hm, h⟩ := (Set.toFinite (Set.Ici s)).exists_maximal ⟨s, le_rfl⟩
  exact ⟨m, hm, fun y hy => h (le_trans hm hy) hy⟩

/-- A strictly monotone function is injective on every chain. -/
theorem injOn_of_strictMono_of_isChain {β : Type*} [Preorder β] {ρ : α → β} (hρ : StrictMono ρ)
    {C : Set α} (hC : IsChain (· ≤ ·) C) : Set.InjOn ρ C := by
  intro a ha b hb hab
  rcases hC.total ha hb with h | h
  · exact h.eq_or_lt.resolve_right fun h => (hρ h).ne hab
  · exact (h.eq_or_lt.resolve_right fun h => (hρ h).ne' hab).symm

/-- A maximal chain in a nonempty poset is nonempty. -/
theorem IsMaxChain.nonempty [Nonempty α] {C : Set α} (hC : IsMaxChain (· ≤ ·) C) :
    C.Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty α›
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := hC.2 (Set.subsingleton_singleton (a := a)).isChain (by simp [h])
  simp [h] at this

/-- In a finite poset, a nonempty maximal chain contains a minimal element. -/
theorem IsMaxChain.exists_isMin_mem [Finite α] {C : Set α} (hC : IsMaxChain (· ≤ ·) C)
    (hne : C.Nonempty) : ∃ b ∈ C, IsMin b := by
  obtain ⟨b, hb⟩ := (Set.toFinite C).exists_minimal hne
  refine ⟨b, hb.1, fun y hy => ?_⟩
  have hyC : y ∈ C := IsMaxChain.mem_of_forall_comparable hC fun c hc => by
    rcases hC.1.total hb.1 hc with h | h
    · exact Or.inr (hy.trans h)
    · exact Or.inr (hy.trans (hb.2 hc h))
  exact hb.2 hyC hy

/-- In a finite poset, a non-maximal element of a maximal chain is covered by an element of the
chain. -/
theorem IsMaxChain.exists_covBy_mem [Finite α] {C : Set α} (hC : IsMaxChain (· ≤ ·) C) {a : α}
    (ha : a ∈ C) (hna : ¬IsMax a) : ∃ b ∈ C, a ⋖ b := by
  have hS : {c | c ∈ C ∧ a < c}.Nonempty := by
    by_contra hS
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hS
    obtain ⟨z, hz⟩ := not_isMax_iff.1 hna
    have hzC : z ∈ C := IsMaxChain.mem_of_forall_comparable hC fun c hc => by
      rcases hC.1.total ha hc with h | h
      · rcases h.eq_or_lt with rfl | h
        · exact Or.inl hz.le
        · exact absurd ⟨hc, h⟩ (hS c)
      · exact Or.inl (h.trans hz.le)
    exact hS z ⟨hzC, hz⟩
  obtain ⟨b, ⟨hbC, hab⟩, hbmin⟩ := (Set.toFinite _).exists_minimal hS
  refine ⟨b, hbC, ⟨hab, fun w haw hwb => ?_⟩⟩
  have hwC : w ∈ C := IsMaxChain.mem_of_forall_comparable hC fun c hc => by
    rcases hC.1.total ha hc with h | h
    · rcases h.eq_or_lt with rfl | h
      · exact Or.inl haw.le
      · rcases hC.1.total hbC hc with h' | h'
        · exact Or.inr (hwb.le.trans h')
        · exact Or.inr (hwb.le.trans (hbmin ⟨hc, h⟩ h'))
    · exact Or.inl (h.trans haw.le)
  exact hwb.not_ge (hbmin ⟨hwC, haw⟩ hwb.le)

/-- If a finite nonempty poset carries a function `ρ` vanishing on minimal elements, rising by
one along covers and equal to `n` on maximal elements, then it is graded of rank `n`. -/
theorem isGradedOfRank_of_rankFn_aux [Finite α] [Nonempty α] {n : ℕ} (ρ : α → ℕ)
    (h₀ : ∀ s : α, IsMin s → ρ s = 0) (h₁ : ∀ s t : α, s ⋖ t → ρ t = ρ s + 1)
    (hmax : ∀ s : α, IsMax s → ρ s = n) : IsGradedOfRank α n := by
  intro C hC
  have hmono := strictMono_of_rankFn ρ h₁
  have himage : ρ '' C = Set.Iic n := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, -, rfl⟩
      obtain ⟨m, hxm, hm⟩ := exists_le_isMax_of_finite x
      rw [Set.mem_Iic, ← hmax m hm]
      exact hmono.monotone hxm
    · suffices h : ∀ k ≤ n, ∃ a ∈ C, ρ a = k from fun k hk => h k hk
      intro k
      induction k with
      | zero =>
        intro _
        obtain ⟨b, hb, hbm⟩ := IsMaxChain.exists_isMin_mem hC (IsMaxChain.nonempty hC)
        exact ⟨b, hb, h₀ b hbm⟩
      | succ k ih =>
        intro hk
        obtain ⟨a, ha, rfl⟩ := ih (by omega)
        obtain ⟨b, hb, hab⟩ := IsMaxChain.exists_covBy_mem hC ha fun h => by
          have := hmax a h
          omega
        exact ⟨b, hb, h₁ a b hab⟩
  rw [← (injOn_of_strictMono_of_isChain hmono hC.1).encard_image, himage, ← Finset.coe_Iic,
    Set.encard_coe_eq_coe_finsetCard]
  simp

/-- In a graded poset the rank is strictly monotone. -/
theorem IsGraded.posetRank_strictMono (hP : IsGraded α) : StrictMono (posetRank : α → ℕ) := by
  intro s t hst
  unfold posetRank
  have h1 := hP.1 s
  have h2 := hP.1 t
  have := Order.height_strictMono hst (lt_top_iff_ne_top.2 h1)
  lift height s to ℕ using h1 with a
  lift height t to ℕ using h2 with b
  simpa using this

/-- In a graded poset the rank rises by one along a cover. -/
theorem IsGraded.posetRank_covBy (hP : IsGraded α) {s t : α} (hst : s ⋖ t) :
    posetRank t = posetRank s + 1 := by
  unfold posetRank
  rw [hP.2 s t hst, ENat.toNat_add (hP.1 s) (by simp)]
  rfl

/-- A finite poset is graded of rank `n` iff it is nonempty, graded (heights rise by one along
covers), and every maximal element has rank `n`. -/
@[enumerative_combinatorics "lem_3_1_p281_graded_iff"]
theorem isGradedOfRank_iff [Finite α] {n : ℕ} :
    IsGradedOfRank α n ↔ Nonempty α ∧ IsGraded α ∧ ∀ s : α, IsMax s → posetRank s = n := by
  constructor
  · intro hP
    refine ⟨?_, ⟨height_ne_top_of_finite, fun s t hst => ?_⟩, fun s hs => ?_⟩
    · by_contra h
      rw [not_nonempty_iff] at h
      have h0 := hP ∅
        ⟨Set.subsingleton_empty.isChain, fun s _ _ => (Set.eq_empty_of_isEmpty s).symm⟩
      have h1 : ((n + 1 : ℕ) : ℕ∞) = 0 := by
        rw [Set.encard_empty] at h0
        exact_mod_cast h0.symm
      simp at h1
    · have h := (posetRank_spec_of_isGradedOfRank hP).2.1 s t hst
      unfold posetRank at h
      rw [← ENat.natCast_toNat (height_ne_top_of_finite t),
        ← ENat.natCast_toNat (height_ne_top_of_finite s), h]
      push_cast
      rfl
    · obtain ⟨p, hp0, hpl, hplen⟩ := exists_covBy_series_height s
      have h := length_eq_of_isGradedOfRank hP p hp0 (by rwa [hpl])
      simp [posetRank, ← hplen, h]
  · rintro ⟨hne, hg, hmax⟩
    exact isGradedOfRank_of_rankFn_aux posetRank (fun _ => posetRank_eq_zero_of_isMin)
      (fun _ _ => hg.posetRank_covBy) hmax

/-- A recognition principle for graded posets: if a finite nonempty poset carries a function
`ρ` vanishing on minimal elements, rising by one along covers and equal to `n` on maximal
elements, then it is graded of rank `n` with rank function `ρ`. -/
theorem isGradedOfRank_of_rankFn [Finite α] [Nonempty α] {n : ℕ} (ρ : α → ℕ)
    (h₀ : ∀ s : α, IsMin s → ρ s = 0) (h₁ : ∀ s t : α, s ⋖ t → ρ t = ρ s + 1)
    (hmax : ∀ s : α, IsMax s → ρ s = n) :
    IsGradedOfRank α n ∧ ∀ s : α, posetRank s = ρ s :=
  ⟨isGradedOfRank_of_rankFn_aux ρ h₀ h₁ hmax, fun s => by
    simp [posetRank, height_eq_of_rankFn ρ h₀ h₁ s]⟩

/-- In a graded poset, for `s ≤ t` with `ρ(t) = ρ(s) + n` there is a strict chain from `s` to `t`
of length `n` (a saturated chain). -/
private theorem IsGraded.exists_ltSeries (hP : IsGraded α) (n : ℕ) :
    ∀ s t : α, s ≤ t → posetRank t = posetRank s + n →
      ∃ p : LTSeries α, p.head = s ∧ p.last = t ∧ p.length = n := by
  have hmono := hP.posetRank_strictMono
  induction n with
  | zero =>
    intro s t hst h
    have hst' : s = t := by
      by_contra hne
      have := hmono (lt_of_le_of_ne hst hne)
      omega
    exact ⟨RelSeries.singleton _ s, rfl, hst', rfl⟩
  | succ n ih =>
    intro s t hst h
    have hlt : s < t := by
      refine lt_of_le_of_ne hst ?_
      rintro rfl
      omega
    classical
    have hex : ∃ k, ∃ u, s < u ∧ u ≤ t ∧ posetRank u = k := ⟨_, t, hlt, le_rfl, rfl⟩
    obtain ⟨u, hsu, hut, hu⟩ := Nat.find_spec hex
    have hcov : s ⋖ u := by
      refine ⟨hsu, fun v hsv hvu => ?_⟩
      have h1 := Nat.find_min' hex ⟨v, hsv, hvu.le.trans hut, rfl⟩
      have h2 := hmono hvu
      omega
    have hu1 := hP.posetRank_covBy hcov
    obtain ⟨p, hp1, hp2, hp3⟩ := ih u t hut (by omega)
    exact ⟨p.cons s (by rwa [hp1]), by simp, by simp [hp2], by simp [hp3]⟩

/-- In a graded poset, the length of an interval `[s,t]` is `ρ(t) - ρ(s)`. -/
@[enumerative_combinatorics "lem_3_1_p281_rank_interval"]
theorem intervalLength_eq_posetRank_sub (hP : IsGraded α) {s t : α} (hst : s ≤ t) :
    intervalLength s t = posetRank t - posetRank s := by
  have hsa : height s = (posetRank s : ℕ∞) := (ENat.natCast_toNat (hP.1 s)).symm
  have htb : height t = (posetRank t : ℕ∞) := (ENat.natCast_toNat (hP.1 t)).symm
  have hab : posetRank s ≤ posetRank t := hP.posetRank_strictMono.monotone hst
  suffices krullDim (Set.Icc s t) = ((posetRank t - posetRank s : ℕ) : WithBot ℕ∞) by
    unfold intervalLength posetLength
    rw [this]
    rfl
  -- A strict chain `p` satisfies `height p.head + p.length ≤ height p.last`.
  have hchain : ∀ p : LTSeries α, height p.head + p.length ≤ height p.last := fun p => by
    cases h : height p.head with
    | top =>
      simp only [top_add, top_le_iff]
      exact top_le_iff.1 (h ▸ height_mono p.head_le_last)
    | coe m =>
      obtain ⟨q, hq1, hq2⟩ := exists_series_of_le_height p.head (le_of_eq h.symm)
      have := length_le_height_last (p := q.smash p hq1)
      rw [RelSeries.last_smash, RelSeries.smash_length, hq2] at this
      exact_mod_cast this
  apply le_antisymm
  · refine iSup_le fun p => ?_
    have h0 := hchain (p.map Subtype.val (Subtype.strictMono_coe _))
    rw [LTSeries.head_map, LTSeries.last_map, LTSeries.map_length] at h0
    have h1 : height s ≤ height (p.head : α) := height_mono p.head.2.1
    have h2 : height (p.last : α) ≤ height t := height_mono p.last.2.2
    have h3 : ((posetRank s + p.length : ℕ) : ℕ∞) ≤ (posetRank t : ℕ∞) := by
      push_cast
      rw [← hsa, ← htb]
      exact (add_le_add_left h1 _).trans (h0.trans h2)
    have h4 : posetRank s + p.length ≤ posetRank t := by exact_mod_cast h3
    exact_mod_cast (by omega : p.length ≤ posetRank t - posetRank s)
  · obtain ⟨p, hp1, hp2, hp3⟩ :=
      hP.exists_ltSeries (posetRank t - posetRank s) s t hst (by omega)
    let q : LTSeries (Set.Icc s t) :=
      ⟨p.length, fun i => ⟨p i, by rw [← hp1]; exact p.monotone (Fin.zero_le i),
        by rw [← hp2]; exact p.monotone (Fin.le_last i)⟩, p.step⟩
    have := q.length_le_krullDim
    rwa [show q.length = p.length from rfl, hp3] at this

/-- The height of an element of `Set.Iic t` is its height in the ambient poset. -/
theorem height_coe_Iic {t : α} (x : Set.Iic t) : height (x : α) = height x := by
  apply le_antisymm
  · refine height_le_iff.2 fun p hp => ?_
    let q : LTSeries (Set.Iic t) :=
      ⟨p.length, fun i => ⟨p i, (p.monotone (Fin.le_last i)).trans (hp.trans x.2)⟩, p.step⟩
    have hq : q.last ≤ x := hp
    exact (length_le_height_last (p := q)).trans (height_mono hq)
  · exact height_le_height_apply_of_strictMono _ (Subtype.strictMono_coe _) x

/-- Covers in `Set.Iic t` are the covers of the ambient poset. -/
theorem covBy_coe_Iic_iff {t : α} {x y : Set.Iic t} : (x : α) ⋖ y ↔ x ⋖ y :=
  ⟨fun h => ⟨h.1, fun _ h1 h2 => h.2 h1 h2⟩,
    fun h => ⟨h.1, fun c h1 h2 => h.2 (c := ⟨c, h2.le.trans y.2⟩) h1 h2⟩⟩

/-- A locally finite poset with a `0̂` is graded iff every interval `[0̂,t] = Iic t` is graded of
some rank. -/
@[enumerative_combinatorics "lem_3_1_p281_graded_Iic"]
theorem isGraded_iff_forall_Iic [OrderBot α] [LocallyFiniteOrder α] :
    IsGraded α ↔ ∀ t : α, ∃ n : ℕ, IsGradedOfRank (Set.Iic t) n := by
  have key : ∀ (t : α) (n : ℕ), IsGradedOfRank (Set.Iic t) n ↔
      IsGraded (Set.Iic t) ∧ posetRank (⟨t, le_rfl⟩ : Set.Iic t) = n := by
    intro t n
    rw [isGradedOfRank_iff]
    constructor
    · rintro ⟨-, hg, hmax⟩
      exact ⟨hg, hmax _ fun y _ => y.2⟩
    · rintro ⟨hg, hn⟩
      refine ⟨⟨⟨t, le_rfl⟩⟩, hg, fun x hx => ?_⟩
      obtain rfl : x = ⟨t, le_rfl⟩ := le_antisymm x.2 (hx x.2)
      exact hn
  have hfin : ∀ x : α, height x ≠ ⊤ := fun x => by
    rw [height_coe_Iic (⟨x, le_rfl⟩ : Set.Iic x)]
    exact height_ne_top_of_finite _
  constructor
  · intro hP t
    refine ⟨_, (key t _).2 ⟨⟨fun x => ?_, fun x y hxy => ?_⟩, rfl⟩⟩
    · rw [← height_coe_Iic]
      exact hfin x
    · rw [← height_coe_Iic, ← height_coe_Iic]
      exact hP.2 _ _ (covBy_coe_Iic_iff.2 hxy)
  · intro h
    refine ⟨hfin, fun x y hxy => ?_⟩
    obtain ⟨n, hn⟩ := h y
    have := ((key y n).1 hn).1.2 ⟨x, hxy.le⟩ ⟨y, le_rfl⟩ (covBy_coe_Iic_iff.1 hxy)
    rwa [← height_coe_Iic, ← height_coe_Iic] at this

/-- A graded poset as a `GradeMinOrder ℕ α`, with grade `posetRank`, for Mathlib's `Order.Grade`
API. -/
@[instance_reducible]
noncomputable def IsGraded.gradeMinOrder (hP : IsGraded α) : GradeMinOrder ℕ α where
  grade := posetRank
  grade_strictMono := hP.posetRank_strictMono
  covBy_grade _ _ h := Nat.covBy_iff_add_one_eq.2 (hP.posetRank_covBy h).symm
  isMin_grade a ha := by
    change IsMin (posetRank a)
    rw [posetRank_eq_zero_of_isMin ha]
    exact isMin_bot

end Rank

section Product

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- If `P` is graded of rank `m` and `Q` is graded of rank `n`, then `P × Q` is graded of rank
`m + n`. -/
@[enumerative_combinatorics "lem_3_2_p284_prod_graded"]
theorem isGradedOfRank_prod [Finite α] [Finite β] {m n : ℕ} (hP : IsGradedOfRank α m)
    (hQ : IsGradedOfRank β n) : IsGradedOfRank (α × β) (m + n) := by
  obtain ⟨hPne, hPg, hPmax⟩ := isGradedOfRank_iff.1 hP
  obtain ⟨hQne, hQg, hQmax⟩ := isGradedOfRank_iff.1 hQ
  refine (isGradedOfRank_of_rankFn (fun x : α × β => posetRank x.1 + posetRank x.2) ?_ ?_ ?_).1
  · intro x hx
    rw [Prod.isMin_iff] at hx
    simp [posetRank_eq_zero_of_isMin hx.1, posetRank_eq_zero_of_isMin hx.2]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    rcases Prod.mk_covBy_mk_iff.1 h with ⟨h', rfl⟩ | ⟨h', rfl⟩
    · simp only [hPg.posetRank_covBy h']
      ring
    · simp only [hQg.posetRank_covBy h']
      ring
  · intro x hx
    rw [Prod.isMax_iff] at hx
    simp [hPmax _ hx.1, hQmax _ hx.2]

/-- The height of a pair is at most the sum of the heights of its components. -/
theorem height_prod_le [Finite α] [Finite β] (x : α × β) :
    height x ≤ height x.1 + height x.2 := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    rw [height_eq_iSup_lt_height]
    refine iSup₂_le fun y hy => (add_le_add_left (ih y hy) 1).trans ?_
    rcases Prod.lt_iff.1 hy with ⟨hlt, hle⟩ | ⟨hle, hlt⟩
    · calc height y.1 + height y.2 + 1 = height y.1 + 1 + height y.2 := by ring
        _ ≤ height x.1 + height x.2 := add_le_add (height_add_one_le hlt) (height_mono hle)
    · calc height y.1 + height y.2 + 1 = height y.1 + (height y.2 + 1) := by ring
        _ ≤ height x.1 + height x.2 := add_le_add (height_mono hle) (height_add_one_le hlt)

/-- The height of a pair is at least the sum of the heights of its components. -/
theorem le_height_prod [Finite α] [Finite β] (a : α) (b : β) :
    height a + height b ≤ height (a, b) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (height_ne_top_of_finite a)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (height_ne_top_of_finite b)
  obtain ⟨p, hpl, hpn⟩ := exists_series_of_height_eq_coe a hm.symm
  obtain ⟨q, hql, hqn⟩ := exists_series_of_height_eq_coe b hn.symm
  have hf : StrictMono fun x : α => (x, q.head) := fun _ _ h => Prod.mk_lt_mk_of_lt_of_le h le_rfl
  have hg : StrictMono fun y : β => (a, y) := fun _ _ h => Prod.mk_lt_mk_of_le_of_lt le_rfl h
  have hc : (p.map _ hf).last = (q.map _ hg).head := by
    rw [LTSeries.last_map, LTSeries.head_map, hpl]
  have := length_le_height_last (p := (p.map _ hf).smash (q.map _ hg) hc)
  rw [RelSeries.last_smash, RelSeries.smash_length, LTSeries.last_map, LTSeries.map_length,
    LTSeries.map_length, hql, hpn, hqn] at this
  rw [← hm, ← hn]
  exact_mod_cast this

/-- In a product of finite posets, `height (a, b) = height a + height b`. -/
theorem height_prod [Finite α] [Finite β] (a : α) (b : β) :
    height (a, b) = height a + height b :=
  le_antisymm (height_prod_le (a, b)) (le_height_prod a b)

/-- In a product of finite posets, `ρ(a, b) = ρ(a) + ρ(b)`. -/
theorem posetRank_prod [Finite α] [Finite β] (a : α) (b : β) :
    posetRank (a, b) = posetRank a + posetRank b := by
  simp only [posetRank, height_prod]
  exact ENat.toNat_add (height_ne_top_of_finite a) (height_ne_top_of_finite b)

/-- The rank-generating function of a product is the product of the rank-generating functions:
`F(P × Q, x) = F(P, x) F(Q, x)`. This holds for all finite posets. -/
@[enumerative_combinatorics "lem_3_2_p284_rgf_prod"]
theorem rankGenFun_prod (R : Type*) [CommSemiring R] [Fintype α] [Fintype β] :
    rankGenFun R (α × β) = rankGenFun R α * rankGenFun R β := by
  classical
  simp only [rankGenFun, Fintype.sum_prod_type, Finset.sum_mul_sum, ← pow_add,
    posetRank_prod]

end Product

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

variable {α : Type*} [PartialOrder α]

/-- If `r 0̂ = 0` and `r` rises by one along every cover below `s`, and `[0̂, s]` is finite, then
the height of `s` is `r(s)`. -/
theorem height_eq_of_covBy [OrderBot α] (r : α → ℕ) (h0 : r ⊥ = 0) {s : α}
    (hs : (Set.Iic s).Finite) (hcov : ∀ a b : α, a ⋖ b → b ≤ s → r b = r a + 1) :
    Order.height s = r s := by
  suffices key : ∀ b ∈ Set.Iic s, Order.height b = r b from key s le_rfl
  intro b hb
  refine (hs.wellFoundedOn (r := (· < ·))).induction hb
    (P := fun b => Order.height b = r b) ?_
  intro y hy ih
  -- below `y`, every element lies under some element covered by `y`
  have hcov' : ∀ a, a < y → ∃ c, a ≤ c ∧ c ⋖ y := by
    intro a hay
    have hfin : (Set.Ico a y).Finite := hs.subset fun z hz => hz.2.le.trans hy
    obtain ⟨c, hc⟩ := hfin.exists_maximal ⟨a, le_rfl, hay⟩
    exact ⟨c, hc.prop.1, hc.prop.2, fun z hcz hzy => hc.not_gt ⟨hc.prop.1.trans hcz.le, hzy⟩ hcz⟩
  apply le_antisymm
  · rw [Order.height_le_coe_iff]
    intro z hzy
    obtain ⟨c, hzc, hcy⟩ := hcov' z hzy
    rw [hcov c y hcy hy]
    calc Order.height z ≤ Order.height c := Order.height_mono hzc
      _ = r c := ih c (hcy.lt.le.trans hy) hcy.lt
      _ < ((r c + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self _
  · rcases eq_or_ne y ⊥ with rfl | hne
    · simp [h0]
    · obtain ⟨c, -, hcy⟩ := hcov' ⊥ (bot_lt_iff_ne_bot.2 hne)
      rw [hcov c y hcy hy, Nat.cast_add, Nat.cast_one, ← ih c (hcy.lt.le.trans hy) hcy.lt]
      exact Order.height_add_one_le hcy.lt

/-- If `r 0̂ = 0` and `r` rises by one along every cover below `s`, and `[0̂, s]` is finite, then
`ρ(s) = r(s)`. -/
theorem posetRank_eq_of_covBy [OrderBot α] (r : α → ℕ) (h0 : r ⊥ = 0) {s : α}
    (hs : (Set.Iic s).Finite) (hcov : ∀ a b : α, a ⋖ b → b ≤ s → r b = r a + 1) :
    posetRank s = r s := by
  simp [posetRank, height_eq_of_covBy r h0 hs hcov]

/-- A finite chain of elements all strictly below `x` has at most `height x` elements. -/
theorem card_le_height_of_isChain_of_forall_lt (D : Finset α)
    (hD : IsChain (· ≤ ·) (D : Set α)) {x : α} (hx : ∀ d ∈ D, d < x) :
    (D.card : ℕ∞) ≤ Order.height x := by
  classical
  induction D using Finset.strongInduction generalizing x with
  | H D ih =>
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨m, hm⟩ := D.exists_maximal hne
  have hlt : ∀ d ∈ D.erase m, d < m := by
    intro d hd
    obtain ⟨hdm, hdD⟩ := Finset.mem_erase.1 hd
    refine lt_of_le_of_ne ?_ hdm
    rcases hD.total hdD hm.prop with h | h
    · exact h
    · exact hm.2 hdD h
  have h1 := ih (D.erase m) (Finset.erase_ssubset hm.prop)
    (hD.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))) hlt
  rw [← Finset.card_erase_add_one hm.prop, Nat.cast_add, Nat.cast_one]
  exact le_trans (by gcongr) (Order.height_add_one_le (hx m hm.prop))

/-- A finite chain of elements all strictly below `x` has at most `height x` elements. -/
theorem encard_le_height_of_isChain_of_forall_lt {C : Set α} (hC : C.Finite)
    (hch : IsChain (· ≤ ·) C) {x : α} (hx : ∀ d ∈ C, d < x) : C.encard ≤ Order.height x := by
  rw [hC.encard_eq_coe_toFinset_card]
  exact card_le_height_of_isChain_of_forall_lt _ (by simpa using hch) (by simpa using hx)

/-- A finite bounded poset with a function `r`, `r 0̂ = 0`, rising by one along every cover, is
graded of rank `r 1̂`. -/
theorem isGradedOfRank_of_covBy [Finite α] [BoundedOrder α] (r : α → ℕ) (h0 : r ⊥ = 0)
    (hcov : ∀ a b : α, a ⋖ b → r b = r a + 1) : IsGradedOfRank α (r ⊤) := by
  intro C hC
  -- every element `x` of the maximal chain has at least `r x + 1` elements of `C` below it
  have low : ∀ x ∈ C, (r x : ℕ∞) + 1 ≤ (C ∩ Set.Iic x).encard := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
    intro hx
    rcases eq_or_ne x ⊥ with rfl | hne
    · rw [h0, Nat.cast_zero, zero_add, Set.one_le_encard_iff_nonempty]
      exact ⟨⊥, hx, le_rfl⟩
    have hne' : (C ∩ Set.Iio x).Nonempty := ⟨⊥, hC.bot_mem, bot_lt_iff_ne_bot.2 hne⟩
    obtain ⟨y, hy⟩ := (Set.toFinite _).exists_maximal hne'
    have hyx : y ⋖ x := by
      refine ⟨hy.prop.2, fun z hyz hzx => ?_⟩
      have hzC : z ∈ C := by
        have hins : IsChain (· ≤ ·) (insert z C) := by
          refine hC.1.insert fun c hc _ => ?_
          rcases hC.1.total hc hx with h | h
          · rcases eq_or_lt_of_le h with rfl | h'
            · exact Or.inl hzx.le
            · rcases hC.1.total hc hy.prop.1 with h'' | h''
              · exact Or.inr (h''.trans hyz.le)
              · exact Or.inr ((hy.2 ⟨hc, h'⟩ h'').trans hyz.le)
          · exact Or.inl (hzx.le.trans h)
        rw [hC.2 hins (Set.subset_insert z C)]
        exact Set.mem_insert _ _
      exact hy.not_gt ⟨hzC, hzx⟩ hyz
    rw [hcov y x hyx, Nat.cast_add, Nat.cast_one]
    calc (r y : ℕ∞) + 1 + 1 ≤ (C ∩ Set.Iic y).encard + 1 := by
          gcongr
          exact ih y hy.prop.2 hy.prop.1
      _ = (insert x (C ∩ Set.Iic y)).encard :=
          (Set.encard_insert_of_notMem fun h => hyx.lt.not_ge h.2).symm
      _ ≤ (C ∩ Set.Iic x).encard :=
          Set.encard_le_encard <| Set.insert_subset ⟨hx, le_rfl⟩
            (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 hyx.lt.le))
  -- the elements of `C` other than `1̂` form a chain below `1̂`
  have up : (C \ {⊤}).encard ≤ r ⊤ := by
    rw [← height_eq_of_covBy r h0 (Set.toFinite _) fun a b h _ => hcov a b h]
    exact encard_le_height_of_isChain_of_forall_lt (Set.toFinite _)
      (hC.1.mono Set.sdiff_subset) fun d hd => lt_top_iff_ne_top.2 hd.2
  apply le_antisymm
  · rw [← Set.encard_sdiff_singleton_add_one hC.top_mem]
    gcongr
  · simpa using low ⊤ hC.top_mem

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

variable {α : Type*} [PartialOrder α]

/-- An element lies in the rank-selected subposet `rankSelected α S` iff its rank lies in `S`. -/
theorem mem_rankSelected_iff [Fintype α] {S : Finset ℕ} {x : α} :
    x ∈ rankSelected α S ↔ posetRank x ∈ S := by
  simp [rankSelected]

/-- In a finite graded poset the rank is injective on every chain. -/
theorem rankSel_injOn_of_isChain [Finite α] {n : ℕ} (hP : IsGradedOfRank α n) {C : Set α}
    (hC : IsChain (· ≤ ·) C) : Set.InjOn posetRank C := by
  have hm := (isGradedOfRank_iff.1 hP).2.1.posetRank_strictMono
  intro x hx y hy hxy
  by_contra hne
  rcases hC.total hx hy with h | h
  · exact (hm (h.lt_of_ne hne)).ne hxy
  · exact (hm (h.lt_of_ne (Ne.symm hne))).ne' hxy

/-- A maximal chain of a finite poset graded of rank `n` has an element of every rank `j ≤ n`. -/
theorem rankSel_exists_mem_maxChain [Finite α] {n : ℕ} (hP : IsGradedOfRank α n) {M : Set α}
    (hM : IsMaxChain (· ≤ ·) M) {j : ℕ} (hj : j ≤ n) : ∃ y ∈ M, posetRank y = j := by
  have hsub : posetRank '' M ⊆ ↑(range (n + 1)) := by
    rintro _ ⟨y, -, rfl⟩
    simpa [Nat.lt_succ_iff] using (posetRank_spec_of_isGradedOfRank hP).2.2 y
  have heq : posetRank '' M = ↑(range (n + 1)) := by
    refine Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hsub ?_
    rw [(rankSel_injOn_of_isChain hP hM.1).encard_image, hP M hM, Set.encard_coe_eq_coe_finsetCard,
      card_range]
    simp
  change j ∈ posetRank '' M
  rw [heq]
  simpa [Nat.lt_succ_iff] using hj

/-- A chain of a subtype is a chain of the ambient poset. -/
theorem rankSel_isChain_val_image {p : α → Prop} {C : Set (Subtype p)}
    (hC : IsChain (· ≤ ·) C) : IsChain (· ≤ ·) (Subtype.val '' C) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact hC ha hb fun h => hab (h ▸ rfl)

/-- A chain of `P_S` is maximal iff its set of ranks is all of `S`. -/
theorem rankSel_isMaxChain_iff [Fintype α] {n : ℕ} (hP : IsGradedOfRank α n) {S : Finset ℕ}
    (hS : S ⊆ range (n + 1)) (C : Set (rankSelected α S)) :
    IsMaxChain (· ≤ ·) C ↔
      IsChain (· ≤ ·) (Subtype.val '' C) ∧ posetRank '' (Subtype.val '' C) = ↑S := by
  constructor
  · intro hC
    have hch : IsChain (· ≤ ·) (Subtype.val '' C) := rankSel_isChain_val_image hC.1
    refine ⟨hch, Set.Subset.antisymm ?_ fun j hj => ?_⟩
    · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact mem_rankSelected_iff.1 x.2
    · by_contra hjn
      obtain ⟨M, hM, hsub⟩ := hch.exists_maxChain
      have hjn' : j < n + 1 := by simpa using hS hj
      obtain ⟨y, hyM, hyj⟩ := rankSel_exists_mem_maxChain hP hM (j := j) (by omega)
      have hyS : y ∈ rankSelected α S := mem_rankSelected_iff.2 (hyj ▸ hj)
      have hins : IsChain (· ≤ ·) (insert (⟨y, hyS⟩ : rankSelected α S) C) :=
        hC.1.insert fun c hc _ => hM.1.total hyM (hsub ⟨c, hc, rfl⟩)
      have hyC : (⟨y, hyS⟩ : rankSelected α S) ∈ C :=
        (hC.2 hins (Set.subset_insert _ _)) ▸ Set.mem_insert _ _
      exact hjn ⟨y, ⟨_, hyC, rfl⟩, hyj⟩
  · rintro ⟨hch, himg⟩
    refine ⟨fun a ha b hb hab => hch ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (Subtype.coe_injective.ne hab),
      fun D hD hCD => hCD.antisymm fun x hx => ?_⟩
    have hxS : posetRank x.1 ∈ (S : Set ℕ) := mem_rankSelected_iff.1 x.2
    rw [← himg] at hxS
    obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hxS
    obtain rfl : z = x := Subtype.ext <| rankSel_injOn_of_isChain hP
      (rankSel_isChain_val_image hD) ⟨z, hCD hz, rfl⟩ ⟨x, hx, rfl⟩ hzx
    exact hz

/-- In a finite poset graded of rank `n`, ranks are at most `n`, so selecting the ranks in `S` is
selecting those in `S ∩ [0, n]`. -/
theorem rankSelected_inter_range [Fintype α] {n : ℕ} (hP : IsGradedOfRank α n) (S : Finset ℕ) :
    rankSelected α S = rankSelected α (S ∩ range (n + 1)) := by
  ext x
  simp only [mem_rankSelected_iff, mem_inter, mem_range, iff_self_and]
  exact fun _ => Nat.lt_succ_of_le ((posetRank_spec_of_isGradedOfRank hP).2.2 x)

/-- In a bounded finite poset, the elements of rank `0` are `⊥`. -/
theorem rankSel_posetRank_eq_zero_iff [Finite α] [OrderBot α] {x : α} :
    posetRank x = 0 ↔ x = ⊥ :=
  posetRank_eq_zero_iff.trans isMin_iff_eq_bot

/-- In a bounded finite poset graded of rank `n`, the elements of rank `n` are `⊤`. -/
theorem rankSel_posetRank_eq_iff [Finite α] [BoundedOrder α] {n : ℕ} (hP : IsGradedOfRank α n)
    {x : α} : posetRank x = n ↔ x = ⊤ := by
  obtain ⟨-, hg, hmax⟩ := isGradedOfRank_iff.1 hP
  refine ⟨fun hx => ?_, fun hx => hx ▸ hmax ⊤ isMax_top⟩
  by_contra hne
  have := hg.posetRank_strictMono (lt_top_iff_ne_top.2 hne)
  have := hmax ⊤ isMax_top
  omega

/-- In a bounded finite poset graded of rank `n`, an element whose rank is not in `[1, n - 1]`
is `0̂` or `1̂`. -/
theorem rankSel_eq_bot_or_eq_top [Finite α] [BoundedOrder α] {n : ℕ} (hP : IsGradedOfRank α n)
    {x : α} (hx : posetRank x ∉ Icc 1 (n - 1)) : x = ⊥ ∨ x = ⊤ := by
  have hle := (posetRank_spec_of_isGradedOfRank hP).2.2 x
  rw [mem_Icc] at hx
  by_cases h0 : posetRank x = 0
  · exact Or.inl (rankSel_posetRank_eq_zero_iff.1 h0)
  · exact Or.inr ((rankSel_posetRank_eq_iff hP).1 (by omega))

end EnumerativeCombinatorics
