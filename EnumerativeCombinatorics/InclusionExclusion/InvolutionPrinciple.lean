/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# The involution principle and sieve-equivalence (Section 2.6)

The involution principle (2.32): a sign-preserving bijection `f : X → X'` between sets carrying
sign-reversing involutions `τ`, `τ'` yields a bijection `g : Fix τ → Fix τ'`. Sieve-equivalence
(2.33): bijections `f : X → X'` and `g : Y → Y'` with `Y ⊆ X`, `Y' ⊆ X'` yield a bijection
`h : X - Y → X' - Y'`.

The finite sets `X`, `X'` are finite types; `X - Y` is the complement `Yᶜ`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset Function

section InvolutionPrinciple

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {pos : ι → Prop} {pos' : κ → Prop}
  {τ : ι → ι} {τ' : κ → κ} {f : ι ≃ κ}

omit [Fintype ι] in
/-- Along the iteration of `τ ∘ ψ` from a fixed point of `τ`, as long as no earlier iterate is
fixed by `ψ`, the iterates are positive, and those after the first are not fixed by `τ`. -/
private lemma pos_iterate_and_ne {ψ : ι → ι} (hτi : ∀ y, τ (τ y) = y)
    (hτs : ∀ y, τ y ≠ y → (pos (τ y) ↔ ¬ pos y)) (hτf : ∀ y, τ y = y → pos y)
    (hψs : ∀ y, ψ y ≠ y → (pos (ψ y) ↔ ¬ pos y)) {x : ι} (hx : τ x = x) :
    ∀ n, (∀ k < n, ψ ((τ ∘ ψ)^[k] x) ≠ (τ ∘ ψ)^[k] x) →
      pos ((τ ∘ ψ)^[n] x) ∧ (0 < n → τ ((τ ∘ ψ)^[n] x) ≠ (τ ∘ ψ)^[n] x)
  | 0, _ => ⟨hτf x hx, by simp⟩
  | n + 1, hn => by
    obtain ⟨hp, -⟩ := pos_iterate_and_ne hτi hτs hτf hψs hx n fun k hk => hn k (by omega)
    set y := (τ ∘ ψ)^[n] x
    have hψy : ¬ pos (ψ y) := fun h => ((hψs y (hn n (by omega))).1 h) hp
    have hτψ : τ (ψ y) ≠ ψ y := fun h => hψy (hτf _ h)
    rw [Function.iterate_succ_apply']
    refine ⟨(hτs _ hτψ).2 hψy, fun _ h => hτψ ?_⟩
    simp only [Function.comp_apply, hτi] at h
    exact h.symm

private lemma injective_comp (hτ : IsSignReversingInvolution univ pos τ)
    (hτ' : IsSignReversingInvolution univ pos' τ') :
    Function.Injective (τ ∘ f.symm ∘ τ' ∘ f) := by
  have h1 : Function.Injective τ :=
    Function.LeftInverse.injective (g := τ) fun y => hτ.involutive y (mem_univ _)
  have h2 : Function.Injective τ' :=
    Function.LeftInverse.injective (g := τ') fun y => hτ'.involutive y (mem_univ _)
  exact h1.comp (f.symm.injective.comp (h2.comp f.injective))

/-- From a fixed point `x` of `τ`, if no iterate `(τ f⁻¹ τ' f)ᵏ x` with `k < n` is sent by `f`
into `Fix τ'`, then for `0 < n` the iterate `(τ f⁻¹ τ' f)ⁿ x` is not fixed by `τ`. -/
private lemma iterate_ne_of_lt (hτ : IsSignReversingInvolution univ pos τ)
    (hτ' : IsSignReversingInvolution univ pos' τ') (hf : ∀ x, pos' (f x) ↔ pos x) {x : ι}
    (hx : τ x = x) {n : ℕ} (hn0 : 0 < n)
    (hn : ∀ k < n, τ' (f ((τ ∘ f.symm ∘ τ' ∘ f)^[k] x)) ≠ f ((τ ∘ f.symm ∘ τ' ∘ f)^[k] x)) :
    τ ((τ ∘ f.symm ∘ τ' ∘ f)^[n] x) ≠ (τ ∘ f.symm ∘ τ' ∘ f)^[n] x := by
  -- The conjugate `f⁻¹ τ' f` reverses the sign of each point it moves.
  have pos_conj_iff (y : ι) (hy : f.symm (τ' (f y)) ≠ y) :
      pos (f.symm (τ' (f y))) ↔ ¬ pos y := by
    have hne : τ' (f y) ≠ f y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
    rw [← hf, Equiv.apply_symm_apply, hτ'.sign_reversing _ (mem_univ _) hne, hf]
  exact (pos_iterate_and_ne (ψ := f.symm ∘ τ' ∘ f) (fun y => hτ.involutive y (mem_univ _))
    (fun y => hτ.sign_reversing y (mem_univ _)) (fun y => hτ.fixed_pos y (mem_univ _))
    pos_conj_iff hx n fun k hk h => hn k hk
      (by simpa [Equiv.symm_apply_eq] using h)).2 hn0

/-- (2.32): for `x ∈ Fix τ` some `n ≥ 0` has `f ((τ f⁻¹ τ' f)ⁿ x) ∈ Fix τ'`. -/
@[enumerative_combinatorics "lem_2_6_p243_iterate_exists"]
theorem exists_iterate_mem_fixedPoints (hτ : IsSignReversingInvolution univ pos τ)
    (hτ' : IsSignReversingInvolution univ pos' τ') (hf : ∀ x, pos' (f x) ↔ pos x) {x : ι}
    (hx : x ∈ fixedPoints τ) :
    ∃ n, f ((τ ∘ f.symm ∘ τ' ∘ f)^[n] x) ∈ fixedPoints τ' := by
  by_contra! h
  obtain ⟨a, b, hab, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun n : ℕ => (τ ∘ f.symm ∘ τ' ∘ f)^[n] x
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  have hm : (τ ∘ f.symm ∘ τ' ∘ f)^[b - a] x = x := by
    apply (injective_comp (f := f) hτ hτ').iterate a
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
    exact he.symm
  have := iterate_ne_of_lt hτ hτ' hf hx (n := b - a) (by omega) fun k _ => h k
  rw [hm] at this
  exact this hx

open Classical in
/-- The involution-principle map sends `Fix τ` into `Fix τ'`. -/
theorem mapsTo_involutionPrincipleMap (hτ : IsSignReversingInvolution univ pos τ)
    (hτ' : IsSignReversingInvolution univ pos' τ') (hf : ∀ x, pos' (f x) ↔ pos x) :
    Set.MapsTo (involutionPrincipleMap τ τ' f) (fixedPoints τ) (fixedPoints τ') := by
  intro x hx
  have h : ∃ n, τ' (f ((τ ∘ f.symm ∘ τ' ∘ f)^[n] x)) = f ((τ ∘ f.symm ∘ τ' ∘ f)^[n] x) :=
    exists_iterate_mem_fixedPoints hτ hτ' hf hx
  rw [involutionPrincipleMap, dif_pos h]
  exact Nat.find_spec h

open Classical in
/-- The involution-principle map is injective on `Fix τ`. -/
theorem injOn_involutionPrincipleMap (hτ : IsSignReversingInvolution univ pos τ)
    (hτ' : IsSignReversingInvolution univ pos' τ') (hf : ∀ x, pos' (f x) ↔ pos x) :
    Set.InjOn (involutionPrincipleMap τ τ' f) (fixedPoints τ) := by
  set φ := τ ∘ f.symm ∘ τ' ∘ f
  have key : ∀ x₁ ∈ fixedPoints τ, ∀ x₂ ∈ fixedPoints τ, ∀ n₁ n₂, n₁ ≤ n₂ →
      (∀ k < n₂, τ' (f (φ^[k] x₂)) ≠ f (φ^[k] x₂)) → φ^[n₁] x₁ = φ^[n₂] x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ n₁ n₂ hle hmin he
    have hx : x₁ = φ^[n₂ - n₁] x₂ := by
      apply (injective_comp (f := f) hτ hτ').iterate n₁
      rw [he, ← Function.iterate_add_apply, Nat.add_sub_cancel' hle]
    by_cases h0 : n₂ - n₁ = 0
    · rwa [h0, Function.iterate_zero_apply] at hx
    have := iterate_ne_of_lt hτ hτ' hf hx₂ (n := n₂ - n₁) (by omega)
      fun k hk => hmin k (by omega)
    rw [← hx] at this
    exact absurd hx₁ this
  intro x₁ hx₁ x₂ hx₂ he
  have h₁ : ∃ n, τ' (f (φ^[n] x₁)) = f (φ^[n] x₁) :=
    exists_iterate_mem_fixedPoints hτ hτ' hf hx₁
  have h₂ : ∃ n, τ' (f (φ^[n] x₂)) = f (φ^[n] x₂) :=
    exists_iterate_mem_fixedPoints hτ hτ' hf hx₂
  rw [involutionPrincipleMap, dif_pos h₁, involutionPrincipleMap, dif_pos h₂] at he
  have he' := f.injective he
  rcases le_total (Nat.find h₁) (Nat.find h₂) with hle | hle
  · exact key x₁ hx₁ x₂ hx₂ _ _ hle (fun k hk => Nat.find_min h₂ hk) he'
  · exact (key x₂ hx₂ x₁ hx₁ _ _ hle (fun k hk => Nat.find_min h₁ hk) he'.symm).symm

/-- The involution principle: `involutionPrincipleMap τ τ' f` is a bijection from `Fix τ` onto
`Fix τ'`. -/
@[enumerative_combinatorics "lem_2_6_p243_involution_principle"]
theorem bijOn_involutionPrincipleMap (hτ : IsSignReversingInvolution univ pos τ)
    (hτ' : IsSignReversingInvolution univ pos' τ') (hf : ∀ x, pos' (f x) ↔ pos x) :
    Set.BijOn (involutionPrincipleMap τ τ' f) (fixedPoints τ) (fixedPoints τ') := by
  have hf' : ∀ y, pos (f.symm y) ↔ pos' y := fun y => by rw [← hf, Equiv.apply_symm_apply]
  have hmaps := mapsTo_involutionPrincipleMap hτ hτ' hf
  have hinj := injOn_involutionPrincipleMap hτ hτ' hf
  have hle := Set.ncard_le_ncard_of_injOn _ (mapsTo_involutionPrincipleMap hτ' hτ hf')
    (injOn_involutionPrincipleMap hτ' hτ hf') (Set.toFinite _)
  exact ⟨hmaps, hinj, (Set.eq_of_subset_of_ncard_le hmaps.image_subset
    (by rwa [hinj.ncard_image]) (Set.toFinite _)).symm.subset⟩

end InvolutionPrinciple

section SieveEquivalence

variable {ι κ : Type*} [Finite ι] {Y : Set ι} {Y' : Set κ} (f : ι ≃ κ) (g : Y ≃ Y')

omit [Finite ι] in
/-- Where `f x ∈ Y'`, the sieve step is `g⁻¹ (f x)`. -/
theorem sieveStep_of_mem {x : ι} (hx : f x ∈ Y') :
    sieveStep Y Y' f g x = (g.symm ⟨f x, hx⟩ : ι) := by
  simp [sieveStep, hx]

omit [Finite ι] in
/-- Where `f x ∈ Y'`, the sieve step lands in `Y`. -/
theorem sieveStep_mem {x : ι} (hx : f x ∈ Y') : sieveStep Y Y' f g x ∈ Y := by
  rw [sieveStep_of_mem f g hx]
  exact Subtype.prop _

omit [Finite ι] in
/-- Where `f x ∈ Y'`, `g` sends the sieve step of `x` back to `f x`. -/
theorem apply_sieveStep_of_mem {x : ι} (hx : f x ∈ Y') :
    g ⟨sieveStep Y Y' f g x, sieveStep_mem f g hx⟩ = ⟨f x, hx⟩ := by
  simp only [sieveStep_of_mem f g hx, Subtype.coe_eta, Equiv.apply_symm_apply]

omit [Finite ι] in
/-- The sieve step is injective on the points `x` with `f x ∈ Y'`. -/
theorem eq_of_sieveStep_eq {a b : ι} (ha : f a ∈ Y') (hb : f b ∈ Y')
    (h : sieveStep Y Y' f g a = sieveStep Y Y' f g b) : a = b := by
  rw [sieveStep_of_mem f g ha, sieveStep_of_mem f g hb, Subtype.coe_inj,
    g.symm.apply_eq_iff_eq, Subtype.mk.injEq] at h
  exact f.injective h

/-- For `x ∉ Y`, some iterate of the sieve step leaves `Y'` under `f`. -/
theorem exists_iterate_sieveStep_notMem {x : ι} (hx : x ∉ Y) :
    ∃ n, f ((sieveStep Y Y' f g)^[n] x) ∉ Y' := by
  by_contra! hcon
  set s := sieveStep Y Y' f g
  have key : ∀ i j, i < j → s^[i] x = s^[j] x → False := by
    intro i
    induction i with
    | zero =>
      intro j hj heq
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at heq
      exact hx (heq ▸ sieveStep_mem f g (hcon m))
    | succ i ih =>
      intro j hj heq
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
      exact ih m (by omega) (eq_of_sieveStep_eq f g (hcon i) (hcon m) heq)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => s^[k] x)
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h heq
  · exact key j i h heq.symm

omit [Finite ι] in
/-- `sieveEquivalenceMap Y Y' f g x = f ((g⁻¹ f)ⁿ x)` when the earlier iterates stay in `Y'` under
`f` and the `n`-th leaves it. -/
theorem sieveEquivalenceMap_eq {x : ι} {n : ℕ}
    (hk : ∀ k < n, f ((sieveStep Y Y' f g)^[k] x) ∈ Y')
    (hn : f ((sieveStep Y Y' f g)^[n] x) ∉ Y') :
    sieveEquivalenceMap Y Y' f g x = f ((sieveStep Y Y' f g)^[n] x) := by
  classical
  rw [sieveEquivalenceMap, dif_pos ⟨n, hn⟩]
  congr
  rw [Nat.find_eq_iff]
  exact ⟨hn, fun k hk' => not_not.2 (hk k hk')⟩

/-- The sieve-equivalence map sends `X - Y` into `X' - Y'`. -/
theorem mapsTo_sieveEquivalenceMap :
    Set.MapsTo (sieveEquivalenceMap Y Y' f g) Yᶜ Y'ᶜ := by
  intro x hx
  classical
  have E := exists_iterate_sieveStep_notMem f g (Y' := Y') hx
  rw [sieveEquivalenceMap_eq f g (fun k hk => not_not.1 (Nat.find_min E hk)) (Nat.find_spec E)]
  exact Nat.find_spec E

/-- The sieve-equivalence map of the inverse data `f⁻¹`, `g⁻¹` is a left inverse on
`X - Y`. -/
theorem sieveEquivalenceMap_symm_leftInvOn :
    Set.LeftInvOn (sieveEquivalenceMap Y' Y f.symm g.symm) (sieveEquivalenceMap Y Y' f g) Yᶜ := by
  intro x hx
  classical
  set s := sieveStep Y Y' f g
  set s' := sieveStep Y' Y f.symm g.symm with hs'
  have E := exists_iterate_sieveStep_notMem f g (Y' := Y') hx
  set n := Nat.find E
  have hlt : ∀ k < n, f (s^[k] x) ∈ Y' := fun k hk => not_not.1 (Nat.find_min E hk)
  have hY : ∀ m, 0 < m → m ≤ n → s^[m] x ∈ Y := by
    intro m hm hmn
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    exact sieveStep_mem f g (hlt m (by omega))
  have hiter : ∀ k ≤ n, s'^[k] (f (s^[n] x)) = f (s^[n - k] x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
      have hmn : n - (k + 1) = m := by omega
      rw [hm, hmn, Function.iterate_succ_apply']
      have hmem : f.symm (f (s (s^[m] x))) ∈ Y := by
        rw [Equiv.symm_apply_apply]
        exact sieveStep_mem f g (hlt m (by omega))
      rw [hs', sieveStep_of_mem f.symm g.symm hmem, Equiv.symm_symm]
      simp only [Equiv.symm_apply_apply]
      exact congrArg Subtype.val (apply_sieveStep_of_mem f g (hlt m (by omega)))
  rw [sieveEquivalenceMap_eq f g hlt (Nat.find_spec E),
    sieveEquivalenceMap_eq f.symm g.symm (n := n)]
  · rw [hiter n le_rfl, Nat.sub_self, Function.iterate_zero_apply, Equiv.symm_apply_apply]
  · intro k hk
    rw [hiter k hk.le, Equiv.symm_apply_apply]
    exact hY _ (by omega) (by omega)
  · rw [hiter n le_rfl, Nat.sub_self, Function.iterate_zero_apply, Equiv.symm_apply_apply]
    exact hx

/-- (2.33): for `x ∈ X - Y` exactly one `n ≥ 0` has the iterates `f ((g⁻¹ f)ᵏ x)`, `k < n`, in `Y'`
(so that `(g⁻¹ f)ⁿ x` is defined) and `f ((g⁻¹ f)ⁿ x) ∈ X' - Y'`. -/
@[enumerative_combinatorics "lem_2_6_p244_iterate_unique"]
theorem existsUnique_sieveStep_iterate {x : ι} (hx : x ∉ Y) :
    ∃! n, (∀ k < n, f ((sieveStep Y Y' f g)^[k] x) ∈ Y') ∧
      f ((sieveStep Y Y' f g)^[n] x) ∉ Y' := by
  classical
  have E := exists_iterate_sieveStep_notMem f g (Y' := Y') hx
  refine ⟨Nat.find E, ⟨fun k hk => not_not.1 (Nat.find_min E hk), Nat.find_spec E⟩, ?_⟩
  rintro m ⟨hm, hm'⟩
  rcases lt_trichotomy m (Nat.find E) with h | h | h
  · exact absurd (not_not.1 (Nat.find_min E h)) hm'
  · exact h
  · exact absurd (hm _ h) (Nat.find_spec E)

/-- Sieve-equivalence: `sieveEquivalenceMap Y Y' f g` is a bijection from `Yᶜ` onto `Y'ᶜ`. -/
@[enumerative_combinatorics "lem_2_6_p244_sieve_equivalence"]
theorem bijOn_sieveEquivalenceMap : Set.BijOn (sieveEquivalenceMap Y Y' f g) Yᶜ Y'ᶜ := by
  have : Finite κ := Finite.of_equiv ι f
  have hright := sieveEquivalenceMap_symm_leftInvOn f.symm g.symm
  rw [Equiv.symm_symm, Equiv.symm_symm] at hright
  exact Set.InvOn.bijOn ⟨sieveEquivalenceMap_symm_leftInvOn f g, hright⟩
    (mapsTo_sieveEquivalenceMap f g) (mapsTo_sieveEquivalenceMap f.symm g.symm)

end SieveEquivalence

end EnumerativeCombinatorics
