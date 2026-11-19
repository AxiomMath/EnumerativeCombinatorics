/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.FreeGroupIdentityLanguage

/-!
# The series of the words reducing to the identity of a free group is algebraic (Example 6.6.8)

Example 6.6.8 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 206. With the
languages `Δ`, `G_t = primeWords t` and `B_t = branchWords t` of
`EnumerativeCombinatorics.NoncommutativeSeries.FreeGroupIdentityLanguage`:

* the three identities `Δ = 1 + Δ ∑_t G_t`, `G_t = t B_t t̄` and `B_t = 1 + B_t ∑_{q ≠ t̄} G_q`
  hold in `K⟨⟨X⟩⟩`, by unique factorization into words of `G_t`;
* hence `Δ`, read as the series `∑_{w ∈ Δ} w`, is algebraic over every commutative ring `K`, and
  the language `Δ` is algebraic.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open NCPowerSeries

/-! ### Languages read as series -/

namespace NCPowerSeries

variable {X : Type*} (K : Type*) [Semiring K]

open Classical in
/-- The coefficient of a word `w` in the series of a language `L` is `1` if `w ∈ L` and `0`
otherwise. -/
theorem coeff_ofLanguage (L : Language X) (w : FreeMonoid X) :
    coeff w (ofLanguage K L) = if w.toList ∈ L then 1 else 0 := rfl

/-- The product of two languages read as series, when every word of the product language has a
unique factorization `w = ab` with `a ∈ L` and `b ∈ M`. -/
theorem ofLanguage_mul_ofLanguage {L M : Language X}
    (huniq : ∀ a ∈ L, ∀ b ∈ M, ∀ c ∈ L, ∀ d ∈ M, a ++ b = c ++ d → a = c) :
    ofLanguage K L * ofLanguage K M = ofLanguage K (L * M) := by
  classical
  have hN : ∀ w, w ∈ L * M ↔ ∃ a ∈ L, ∃ b ∈ M, w = a ++ b := fun w => by
    rw [Language.mem_mul]
    simp only [eq_comm]
  ext w
  rw [coeff_mul, coeff_ofLanguage]
  have key : ∀ p ∈ splits w, coeff p.1 (ofLanguage K L) * coeff p.2 (ofLanguage K M) =
      if p.1.toList ∈ L ∧ p.2.toList ∈ M then 1 else 0 := by
    intro p _
    simp only [coeff_ofLanguage]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl key]
  split_ifs with hw
  · obtain ⟨a, ha, b, hb, hab⟩ := (hN _).1 hw
    rw [Finset.sum_eq_single (FreeMonoid.ofList a, FreeMonoid.ofList b)]
    · simp [ha, hb]
    · rintro ⟨u, v⟩ huv hne
      rw [if_neg]
      rintro ⟨hu, hv⟩
      apply hne
      have hw' : u.toList ++ v.toList = a ++ b := by
        rw [← hab, ← FreeMonoid.toList_mul, mem_splits.1 huv]
      obtain rfl := huniq _ hu _ hv _ ha _ hb hw'
      obtain rfl := List.append_cancel_left hw'
      simp
    · intro h
      refine absurd (mem_splits.2 ?_) h
      apply FreeMonoid.toList.injective
      simp [hab]
  · refine Finset.sum_eq_zero fun p hp => if_neg ?_
    rintro ⟨hu, hv⟩
    exact hw ((hN _).2 ⟨_, hu, _, hv, by rw [← mem_splits.1 hp, FreeMonoid.toList_mul]⟩)

/-- A finite sum of pairwise disjoint languages read as series is their union. -/
theorem sum_ofLanguage {ι : Type*} (s : Finset ι) (L : ι → Language X)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, ∀ w, w ∈ L i → w ∈ L j → i = j) :
    ∑ i ∈ s, ofLanguage K (L i) = ofLanguage K (⨆ i ∈ s, L i) := by
  classical
  have hN : ∀ w, w ∈ ⨆ i ∈ s, L i ↔ ∃ i ∈ s, w ∈ L i := fun w => by
    simp only [Language.mem_iSup, exists_prop]
  ext w
  have hc : ∀ S : Finset ι,
      coeff w (∑ i ∈ S, ofLanguage K (L i)) = ∑ i ∈ S, coeff w (ofLanguage K (L i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [coeff_zero]
    | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coeff_add, ih]
  rw [hc]
  simp only [coeff_ofLanguage]
  split_ifs with hw
  · obtain ⟨i, hi, hwi⟩ := (hN _).1 hw
    rw [Finset.sum_eq_single i (fun j hj hji => if_neg fun h => hji (hdisj _ hj _ hi _ h hwi))
      (fun h => absurd hi h), if_pos hwi]
  · exact Finset.sum_eq_zero fun i hi => if_neg fun h => hw ((hN _).2 ⟨i, hi, h⟩)

/-- A language containing the empty word, read as a series, is `1` plus the series of its
nonempty words. -/
theorem ofLanguage_eq_one_add {L M : Language X} (h : ∀ w, w ∈ L ↔ w = [] ∨ w ∈ M)
    (h0 : [] ∉ M) : ofLanguage K L = 1 + ofLanguage K M := by
  classical
  ext w
  rw [coeff_add, coeff_one, coeff_ofLanguage, coeff_ofLanguage]
  by_cases hw : w = 1
  · subst hw
    simp [h0, (h []).2 (Or.inl rfl)]
  · have hw' : w.toList ≠ [] := fun h' => hw (FreeMonoid.toList.injective (by simpa using h'))
    simp [hw, h, hw']

omit [Semiring K] in
/-- A word lies in the singleton language `{s}` if and only if it equals `s`. -/
theorem mem_singleton_language {w s : List X} : w ∈ ({s} : Language X) ↔ w = s :=
  Iff.rfl

/-- A letter is the series of the language `{x}`. -/
theorem ofLetter_eq_ofLanguage (x : X) :
    (ofLetter x : NCPowerSeries X K) = ofLanguage K {[x]} := by
  classical
  ext w
  rw [coeff_ofLanguage]
  change (if w = FreeMonoid.of x then (1 : K) else 0) = _
  by_cases hw : w = FreeMonoid.of x
  · subst hw
    rw [if_pos rfl, if_pos (mem_singleton_language.2 (FreeMonoid.toList_of x))]
  · rw [if_neg hw, if_neg]
    intro h
    exact hw (FreeMonoid.toList.injective (by simpa using mem_singleton_language.1 h))

end NCPowerSeries

/-! ### Words of `Δ` and of `G_t` -/

variable {α : Type*}

attribute [local simp] wordToFreeGroup_ofList_append wordToFreeGroup_ofList_singleton

/-- The image in the free group of a one-letter word is the image of that letter. -/
@[simp]
theorem wordToFreeGroup_of (s : α ⊕ α) :
    wordToFreeGroup (FreeMonoid.of s) = letterToFreeGroup s :=
  FreeMonoid.lift_eval_of _ _

/-- A word of `G_t` is nonempty. -/
theorem ne_nil_of_mem_primeWords {t : α ⊕ α} {w : List (α ⊕ α)} (hw : w ∈ primeWords t) :
    w ≠ [] := by
  obtain ⟨v, rfl⟩ := hw.2.1
  exact List.cons_ne_nil _ _

/-- The languages `G_t` are pairwise disjoint: a word of `G_t` begins with `t`. -/
theorem eq_of_mem_primeWords_of_mem_primeWords {s t : α ⊕ α} {w : List (α ⊕ α)}
    (hs : w ∈ primeWords s) (ht : w ∈ primeWords t) : s = t := by
  obtain ⟨v, rfl⟩ := hs.2.1
  obtain ⟨v', h⟩ := ht.2.1
  exact (List.cons.inj h).1

/-- The factorization `w = u g` with `u ∈ Δ` and `g` in some `G_t` is unique. -/
theorem eq_of_append_eq_append_of_mem_primeWords {a b c d : List (α ⊕ α)} {s s' : α ⊕ α}
    (ha : a ∈ freeGroupIdentityLanguage α) (hb : b ∈ primeWords s)
    (hc : c ∈ freeGroupIdentityLanguage α) (hd : d ∈ primeWords s') (h : a ++ b = c ++ d) :
    a = c := by
  have hne : a ++ b ≠ [] := fun h' => ne_nil_of_mem_primeWords hb (List.append_eq_nil_iff.1 h').2
  have := (existsUnique_append_mem_primeWords
    (append_mem_freeGroupIdentityLanguage ha hb.1) hne).unique (y₁ := (a, b)) (y₂ := (c, d))
    ⟨ha, ⟨s, hb⟩, rfl⟩ ⟨hc, ⟨s', hd⟩, h⟩
  exact congrArg Prod.fst this

/-- Two letters whose images in the free group have reduced words with the same first letter are
equal. -/
theorem eq_of_head_toWord_letterToFreeGroup [DecidableEq α] {s s' : α ⊕ α}
    (h : (letterToFreeGroup s).toWord.head? = (letterToFreeGroup s').toWord.head?) : s = s' := by
  cases s <;> cases s' <;>
    simp_all [letterToFreeGroup, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev]

/-- The empty word lies in `B_t`. -/
theorem nil_mem_branchWords (t : α ⊕ α) : [] ∈ branchWords t := by
  refine mem_branchWords_iff.2 ⟨nil_mem_freeGroupIdentityLanguage, fun p hp => ?_⟩
  rw [List.prefix_nil.1 hp, FreeMonoid.ofList_nil, map_one]
  exact (letterToFreeGroup_ne_one _).symm

/-- A prefix of `a ++ b` is either a prefix of `a` or of the form `a ++ p'` with `p'` a prefix of
`b`. -/
theorem prefix_append_cases {p a b : List (α ⊕ α)} (hp : p <+: a ++ b) :
    p <+: a ∨ ∃ p', p' <+: b ∧ p = a ++ p' := by
  obtain ⟨r, hr⟩ := hp
  rcases List.append_eq_append_iff.1 hr with ⟨a', ha, -⟩ | ⟨c', hc, hb⟩
  · exact Or.inl ⟨a', ha.symm⟩
  · exact Or.inr ⟨c', ⟨r, hb.symm⟩, hc⟩

/-- Appending a word of `G_q` with `q ≠ t̄` to a word of `B_t` gives a word of `B_t`. -/
theorem append_mem_branchWords {t q : α ⊕ α} {a b : List (α ⊕ α)}
    (ha : a ∈ branchWords t) (hb : b ∈ primeWords q) (hq : q ≠ t.swap) :
    a ++ b ∈ branchWords t := by
  classical
  have haΔ := (mem_branchWords_iff.1 ha).1
  refine mem_branchWords_iff.2 ⟨append_mem_freeGroupIdentityLanguage haΔ hb.1, fun p hp => ?_⟩
  rcases prefix_append_cases hp with hp | ⟨p', hp', rfl⟩
  · exact (mem_branchWords_iff.1 ha).2 p hp
  change wordToFreeGroup (FreeMonoid.ofList a) = 1 at haΔ
  rw [wordToFreeGroup_ofList_append, haΔ, one_mul]
  intro hφ
  by_cases hp'0 : p' = []
  · subst hp'0
    rw [FreeMonoid.ofList_nil, map_one] at hφ
    exact letterToFreeGroup_ne_one _ hφ.symm
  by_cases hp'b : p' = b
  · subst hp'b
    rw [show wordToFreeGroup (FreeMonoid.ofList p') = 1 from hb.1] at hφ
    exact letterToFreeGroup_ne_one _ hφ.symm
  have hhead := head_toWord_wordToFreeGroup_of_mem_primeWords hb hp' hp'0 hp'b
  rw [hφ] at hhead
  exact hq (eq_of_head_toWord_letterToFreeGroup hhead).symm

/-- If `u g ∈ B_t` with `u ∈ Δ` and `g ∈ G_q`, then `q ≠ t̄`. -/
theorem ne_swap_of_append_mem_branchWords {t q : α ⊕ α} {u g : List (α ⊕ α)}
    (hw : u ++ g ∈ branchWords t) (hu : u ∈ freeGroupIdentityLanguage α)
    (hg : g ∈ primeWords q) : q ≠ t.swap := by
  rintro rfl
  obtain ⟨g', rfl⟩ := hg.2.1
  apply (mem_branchWords_iff.1 hw).2 (u ++ [t.swap]) ⟨g', by simp⟩
  change wordToFreeGroup (FreeMonoid.ofList u) = 1 at hu
  simp [hu]

/-- If `u g ∈ B_t` and `u ∈ Δ`, then `u ∈ B_t`. -/
theorem mem_branchWords_of_append_mem {t : α ⊕ α} {u g : List (α ⊕ α)}
    (hw : u ++ g ∈ branchWords t) (hu : u ∈ freeGroupIdentityLanguage α) :
    u ∈ branchWords t :=
  mem_branchWords_iff.2 ⟨hu, fun p hp => (mem_branchWords_iff.1 hw).2 p
    (hp.trans (List.prefix_append _ _))⟩

open NCPowerSeries

/-- The identity `Δ = 1 + Δ ∑_{t ∈ X} G_t` in `K⟨⟨X⟩⟩` (Example 6.6.8, p. 206). -/
@[enumerative_combinatorics "lem_6_6_p206_delta_equations"]
theorem ofLanguage_freeGroupIdentityLanguage_eq (K : Type*) [Semiring K] [Fintype α] :
    ofLanguage K (freeGroupIdentityLanguage α) =
      1 + ofLanguage K (freeGroupIdentityLanguage α) * ∑ t, ofLanguage K (primeWords t) := by
  have hP : ∀ b, b ∈ ⨆ t ∈ (Finset.univ : Finset (α ⊕ α)), primeWords t ↔
      ∃ t, b ∈ primeWords t := fun b => by
    simp only [Language.mem_iSup, Finset.mem_univ, exists_const]
  rw [sum_ofLanguage K _ primeWords
      (fun i _ j _ w hi hj => eq_of_mem_primeWords_of_mem_primeWords hi hj),
    ofLanguage_mul_ofLanguage K ?_]
  · refine ofLanguage_eq_one_add K (fun w => ?_) ?_
    · simp only [Language.mem_mul, hP]
      constructor
      · intro hw
        by_cases hne : w = []
        · exact Or.inl hne
        obtain ⟨⟨u, g⟩, ⟨hu, hg, rfl⟩, -⟩ := existsUnique_append_mem_primeWords hw hne
        exact Or.inr ⟨u, hu, g, hg, rfl⟩
      · rintro (rfl | ⟨a, ha, b, ⟨s, hb⟩, rfl⟩)
        · exact nil_mem_freeGroupIdentityLanguage
        · exact append_mem_freeGroupIdentityLanguage ha hb.1
    · simp only [Language.mem_mul, hP]
      rintro ⟨a, -, b, ⟨s, hb⟩, h⟩
      exact ne_nil_of_mem_primeWords hb (List.append_eq_nil_iff.1 h).2
  · intro a ha b hb c hc d hd h
    obtain ⟨s, hb⟩ := (hP b).1 hb
    obtain ⟨s', hd⟩ := (hP d).1 hd
    exact eq_of_append_eq_append_of_mem_primeWords ha hb hc hd h

/-- The identity `G_t = t B_t t̄` in `K⟨⟨X⟩⟩` (Example 6.6.8, p. 206). -/
@[enumerative_combinatorics "lem_6_6_p206_delta_eq_prime"]
theorem ofLanguage_primeWords_eq (K : Type*) [Semiring K] (t : α ⊕ α) :
    ofLanguage K (primeWords t) =
      ofLetter t * ofLanguage K (branchWords t) * ofLetter t.swap := by
  rw [ofLetter_eq_ofLanguage, ofLetter_eq_ofLanguage,
    ofLanguage_mul_ofLanguage K (fun a ha _ _ c hc _ _ _ => by
      rw [mem_singleton_language.1 ha, mem_singleton_language.1 hc]),
    ofLanguage_mul_ofLanguage K ?_]
  · congr 1
    refine Language.ext fun w => ?_
    simp only [Language.mem_mul, mem_singleton_language]
    constructor
    · intro hw
      have hlast := getLast?_eq_swap_of_mem_primeWords hw
      obtain ⟨v', rfl⟩ := hw.2.1
      rcases List.eq_nil_or_concat v' with rfl | ⟨v, b, rfl⟩
      · cases t <;> simp at hlast
      · simp only [List.concat_eq_append] at hlast hw ⊢
        obtain rfl : b = t.swap := by
          rw [← List.cons_append, List.getLast?_concat] at hlast
          exact Option.some.inj hlast
        exact ⟨t :: v, ⟨[t], rfl, v, hw, rfl⟩, [t.swap], rfl, by simp⟩
    · rintro ⟨_, ⟨_, rfl, v, hv, rfl⟩, _, rfl, rfl⟩
      exact hv
  · intro a _ b hb c _ d hd h
    rw [mem_singleton_language.1 hb, mem_singleton_language.1 hd] at h
    exact List.append_cancel_right h

/-- The identity `B_t = 1 + B_t ∑_{q ∈ X, q ≠ t̄} G_q` in `K⟨⟨X⟩⟩` (Example 6.6.8, p. 206). -/
@[enumerative_combinatorics "lem_6_6_p206_delta_eq_branch"]
theorem ofLanguage_branchWords_eq (K : Type*) [Semiring K] [Fintype α] [DecidableEq α]
    (t : α ⊕ α) :
    ofLanguage K (branchWords t) =
      1 + ofLanguage K (branchWords t) *
        ∑ q ∈ Finset.univ.erase t.swap, ofLanguage K (primeWords q) := by
  have hP : ∀ b, b ∈ ⨆ q ∈ Finset.univ.erase t.swap, primeWords q ↔
      ∃ q ∈ Finset.univ.erase t.swap, b ∈ primeWords q := fun b => by
    simp only [Language.mem_iSup, exists_prop]
  rw [sum_ofLanguage K _ primeWords
      (fun i _ j _ w hi hj => eq_of_mem_primeWords_of_mem_primeWords hi hj),
    ofLanguage_mul_ofLanguage K ?_]
  · refine ofLanguage_eq_one_add K (fun w => ?_) ?_
    · simp only [Language.mem_mul, hP]
      constructor
      · intro hw
        by_cases hne : w = []
        · exact Or.inl hne
        obtain ⟨⟨u, g⟩, ⟨hu, ⟨q, hg⟩, rfl⟩, -⟩ :=
          existsUnique_append_mem_primeWords (mem_branchWords_iff.1 hw).1 hne
        exact Or.inr ⟨u, mem_branchWords_of_append_mem hw hu, g, ⟨q, Finset.mem_erase.2
          ⟨ne_swap_of_append_mem_branchWords hw hu hg, Finset.mem_univ _⟩, hg⟩, rfl⟩
      · rintro (rfl | ⟨a, ha, b, ⟨q, hq, hb⟩, rfl⟩)
        · exact nil_mem_branchWords t
        · exact append_mem_branchWords ha hb (Finset.mem_erase.1 hq).1
    · simp only [Language.mem_mul, hP]
      rintro ⟨a, -, b, ⟨q, -, hb⟩, h⟩
      exact ne_nil_of_mem_primeWords hb (List.append_eq_nil_iff.1 h).2
  · intro a ha b hb c hc d hd h
    obtain ⟨s, -, hb⟩ := (hP b).1 hb
    obtain ⟨s', -, hd⟩ := (hP d).1 hd
    exact eq_of_append_eq_append_of_mem_primeWords (mem_branchWords_iff.1 ha).1 hb
      (mem_branchWords_iff.1 hc).1 hd h

/-! ### The proper algebraic system of `Δ` -/

section LowCoeff

variable {Y K : Type*} [CommRing K]

/-- If `f` vanishes on the words of length `< m` and `g` on those of length `< k`, then `fg`
vanishes on the words of length `< m + k`. -/
theorem coeff_mul_eq_zero_of_length_lt {f g : MonoidAlgebra K (FreeMonoid Y)} {m k : ℕ}
    (hf : ∀ w : FreeMonoid Y, w.length < m → f.coeff w = 0)
    (hg : ∀ w : FreeMonoid Y, w.length < k → g.coeff w = 0) (w : FreeMonoid Y)
    (hw : w.length < m + k) : (f * g).coeff w = 0 := by
  rw [MonoidAlgebra.coeff_mul_antidiag f g w (splits w) mem_splits]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hl := congrArg FreeMonoid.length (mem_splits.1 hp)
  rw [FreeMonoid.length_mul] at hl
  by_cases h1 : p.1.length < m
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- The polynomial of a single letter `y` vanishes on the empty word. -/
theorem coeff_of_of_eq_zero_of_length_lt (y : Y) (w : FreeMonoid Y) (hw : w.length < 1) :
    (MonoidAlgebra.of K (FreeMonoid Y) (FreeMonoid.of y)).coeff w = 0 := by
  classical
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  rintro rfl
  simp at hw

/-- If each `f i` vanishes on the words of length `< m`, so does `∑ i ∈ s, f i`. -/
theorem coeff_sum_eq_zero_of_length_lt {ι : Type*} (s : Finset ι)
    (f : ι → MonoidAlgebra K (FreeMonoid Y)) {m : ℕ}
    (hf : ∀ i ∈ s, ∀ w : FreeMonoid Y, w.length < m → (f i).coeff w = 0) (w : FreeMonoid Y)
    (hw : w.length < m) : (∑ i ∈ s, f i).coeff w = 0 := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi w hw

end LowCoeff

/-- The series of a language containing the empty word has constant coefficient `1`. -/
theorem constantCoeff_ofLanguage {X : Type*} (K : Type*) [Semiring K] {L : Language X}
    (h : [] ∈ L) : constantCoeff (ofLanguage K L) = 1 := by
  change coeff 1 (ofLanguage K L) = 1
  rw [coeff_ofLanguage, FreeMonoid.toList_one, if_pos h]

/-- **Example 6.6.8.** Over a finite alphabet `{x_a, y_a}`, the series `∑_{w ∈ Δ} w` of the words
reducing to the identity of the free group is algebraic, over every commutative ring `K`
(p. 206). -/
@[enumerative_combinatorics "ex_6_6_8"]
theorem isAlgebraicNC_ofLanguage_freeGroupIdentityLanguage (K : Type*) [CommRing K]
    (α : Type*) [Finite α] : IsAlgebraicNC (ofLanguage K (freeGroupIdentityLanguage α)) := by
  classical
  have := Fintype.ofFinite α
  -- The unknowns are `z₀ = Δ - 1` (index `none`) and `z_t = B_t - 1` (index `some t`),
  -- renumbered along `e`.
  let e := Fintype.equivFin (Option (α ⊕ α))
  let n := Fintype.card (Option (α ⊕ α))
  let A := MonoidAlgebra K (FreeMonoid ((α ⊕ α) ⊕ Fin n))
  let xP : α ⊕ α → A := fun s => MonoidAlgebra.of K _ (FreeMonoid.of (Sum.inl s))
  let zP : Fin n → A := fun j => MonoidAlgebra.of K _ (FreeMonoid.of (Sum.inr j))
  -- `q (z_q + 1) q̄`, which becomes `q B_q q̄ = G_q`
  let term : α ⊕ α → A := fun q => xP q * (zP (e (some q)) + 1) * xP q.swap
  let p : Fin n → A := fun j => (zP j + 1) *
    Option.elim (e.symm j) (∑ t, term t) (fun t => ∑ q ∈ Finset.univ.erase t.swap, term q)
  let Δ := ofLanguage K (freeGroupIdentityLanguage α)
  let R : Fin n → NCPowerSeries (α ⊕ α) K := fun j =>
    Option.elim (e.symm j) (Δ - 1) (fun t => ofLanguage K (branchWords t) - 1)
  have hsubst : ∀ y, substNC R (MonoidAlgebra.of K _ (FreeMonoid.of y)) =
      Sum.elim ofLetter R y := fun y => by
    simp only [substNC, MonoidAlgebra.lift_of, FreeMonoid.lift_eval_of]
  have hterm : ∀ q, substNC R (term q) = ofLanguage K (primeWords q) := fun q => by
    simp only [term, xP, zP, map_mul, map_add, map_one, hsubst, Sum.elim_inl, Sum.elim_inr, R,
      Equiv.symm_apply_apply, Option.elim_some, sub_add_cancel]
    exact (ofLanguage_primeWords_eq K q).symm
  have hlow : ∀ j (w : FreeMonoid ((α ⊕ α) ⊕ Fin n)), w.length < 2 → (p j).coeff w = 0 := by
    have hx : ∀ s (w : FreeMonoid ((α ⊕ α) ⊕ Fin n)), w.length < 1 → (xP s).coeff w = 0 :=
      fun s => coeff_of_of_eq_zero_of_length_lt _
    have hterm2 : ∀ q (w : FreeMonoid ((α ⊕ α) ⊕ Fin n)), w.length < 2 →
        (term q).coeff w = 0 := fun q =>
      coeff_mul_eq_zero_of_length_lt (m := 1 + 0) (k := 1)
        (coeff_mul_eq_zero_of_length_lt (hx q) (fun _ h => absurd h (Nat.not_lt_zero _)))
        (hx q.swap)
    intro j
    refine coeff_mul_eq_zero_of_length_lt (m := 0) (k := 2)
      (fun _ h => absurd h (Nat.not_lt_zero _)) ?_
    cases e.symm j <;> exact coeff_sum_eq_zero_of_length_lt _ _ fun q _ => hterm2 q
  refine ⟨n, p, R, e none, fun j => ⟨hlow j 1 (by simp), fun j' => hlow j _ (by simp)⟩,
    fun j => ⟨?_, ?_⟩, ?_⟩
  · cases h : e.symm j with
    | none =>
      simp only [R, h, Option.elim_none, map_sub, map_one, Δ,
        constantCoeff_ofLanguage K nil_mem_freeGroupIdentityLanguage, sub_self]
    | some t =>
      simp only [R, h, Option.elim_some, map_sub, map_one,
        constantCoeff_ofLanguage K (nil_mem_branchWords t), sub_self]
  · have hz : substNC R (zP j) + 1 = Option.elim (e.symm j) Δ
        (fun t => ofLanguage K (branchWords t)) := by
      simp only [zP, hsubst, Sum.elim_inr, R]
      cases e.symm j <;> simp
    simp only [p, map_mul, map_add, map_one, hz]
    cases h : e.symm j with
    | none =>
      simp only [R, h, Option.elim_none, map_sum, hterm]
      exact sub_eq_iff_eq_add'.2 (ofLanguage_freeGroupIdentityLanguage_eq K)
    | some t =>
      simp only [R, h, Option.elim_some, map_sum, hterm]
      exact sub_eq_iff_eq_add'.2 (ofLanguage_branchWords_eq K t)
  · simp only [R, Equiv.symm_apply_apply, Option.elim_none, Δ,
      constantCoeff_ofLanguage K nil_mem_freeGroupIdentityLanguage, map_one]

/-- **Example 6.6.8**, language form. Over a finite alphabet `{x_a, y_a}`, the language `Δ` is
algebraic over every nontrivial commutative ring `K`: it is the support of an algebraic series
(p. 206). -/
@[enumerative_combinatorics "lem_6_6_p206_delta_isAlgebraicLanguage"]
theorem isAlgebraicLanguage_freeGroupIdentityLanguage (K : Type*) [CommRing K] [Nontrivial K]
    (α : Type*) [Finite α] : IsAlgebraicLanguage K (freeGroupIdentityLanguage α) := by
  classical
  refine ⟨_, isAlgebraicNC_ofLanguage_freeGroupIdentityLanguage K α, ?_⟩
  ext l
  change coeff (FreeMonoid.ofList l) (ofLanguage K _) ≠ 0 ↔ _
  rw [coeff_ofLanguage, FreeMonoid.toList_ofList]
  split_ifs with h <;> simp [h]

end EnumerativeCombinatorics
