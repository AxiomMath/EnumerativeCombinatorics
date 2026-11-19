/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Basic

/-!
# The language of words reducing to the identity of a free group (Example 6.6.8)

Example 6.6.8 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 205-206. Over
the alphabet `X = {x_a, y_a}` (here `α ⊕ α`, with `x_a = Sum.inl a` and `y_a = Sum.inr a`), `Δ` is
the language of the words that reduce to the identity of the free group on the `x_a` when each
`y_a` is replaced by `x_a⁻¹` (`freeGroupIdentityLanguage`). For a letter `t`, `t̄` is `t.swap`.

* `primeWords t` is the language `G_t` of the words of `Δ` beginning with `t` that are not the
  product of two nonempty words of `Δ`; every such word ends in `t̄`, so `G_t = t B_t t̄` for the
  language `B_t = branchWords t`.
* Every nonempty word of `Δ` factors uniquely as `u g` with `u ∈ Δ` and `g` in some `G_t`, and
  `B_t` is the set of words of `Δ` no prefix of which evaluates to `t̄`.

The series identities and the algebraicity of `Δ` are in
`EnumerativeCombinatorics.NoncommutativeSeries.FreeGroupIdentitySeries`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open NCPowerSeries

variable {α : Type*}

/-- The language `G_t = {w ∈ Δ : w = tv, w ≠ uu' for u, u' ∈ Δ⁺}` of the words of `Δ` beginning
with the letter `t` that are not a product of two nonempty words of `Δ` (Example 6.6.8, p. 206);
`Δ⁺ = Δ \ {1}`. -/
@[enumerative_combinatorics "def_6_6_p206_prime_words"]
def primeWords (t : α ⊕ α) : Language (α ⊕ α) :=
  {w | w ∈ freeGroupIdentityLanguage α ∧ (∃ v, w = t :: v) ∧
    ∀ u ∈ freeGroupIdentityLanguage α, ∀ u' ∈ freeGroupIdentityLanguage α,
      u ≠ [] → u' ≠ [] → w ≠ u ++ u'}

/-- The language `B_t` defined by `G_t = t B_t t̄`, where `t̄ = t.swap` (`x̄_a = y_a`,
`ȳ_a = x_a`): the words `v` with `t v t̄ ∈ G_t` (Example 6.6.8, p. 206). -/
@[enumerative_combinatorics "def_6_6_p206_branch_words"]
def branchWords (t : α ⊕ α) : Language (α ⊕ α) :=
  {v | t :: (v ++ [t.swap]) ∈ primeWords t}

/-! ### Words, their values in the free group, and reduced words -/

/-- The letter `(a, true)` or `(a, false)` of a reduced word in the free group corresponding to
`x_a = Sum.inl a` or `y_a = Sum.inr a`. -/
def letterToPair : α ⊕ α → α × Bool :=
  Sum.elim (fun a => (a, true)) fun a => (a, false)

/-- The map `letterToPair` from letters to letters of reduced words is injective. -/
theorem letterToPair_injective : Function.Injective (letterToPair : α ⊕ α → α × Bool) := by
  rintro (a | a) (b | b) h <;> simp_all [letterToPair]

/-- The value of a letter `t` in the free group is the one-letter word `letterToPair t`. -/
theorem letterToFreeGroup_eq_mk (t : α ⊕ α) :
    letterToFreeGroup t = FreeGroup.mk [letterToPair t] := by
  cases t <;> rfl

/-- The reduced word of the value of a letter `t` is the single letter `letterToPair t`. -/
theorem toWord_letterToFreeGroup [DecidableEq α] (t : α ⊕ α) :
    (letterToFreeGroup t).toWord = [letterToPair t] := by
  rw [letterToFreeGroup_eq_mk, FreeGroup.toWord_mk, FreeGroup.IsReduced.singleton.reduce_eq]

/-- The value of a letter in the free group is not the identity. -/
theorem letterToFreeGroup_ne_one (t : α ⊕ α) : letterToFreeGroup t ≠ 1 := by
  classical
  intro h
  have := toWord_letterToFreeGroup t
  rw [h, FreeGroup.toWord_one] at this
  exact List.cons_ne_nil _ _ this.symm

/-- The value of `t̄ = t.swap` in the free group is the inverse of the value of `t`. -/
theorem letterToFreeGroup_swap (t : α ⊕ α) :
    letterToFreeGroup t.swap = (letterToFreeGroup t)⁻¹ := by
  cases t <;> simp [letterToFreeGroup]

/-- The value in the free group of a concatenation `p ++ q` is the product of the values. -/
theorem wordToFreeGroup_ofList_append (p q : List (α ⊕ α)) :
    wordToFreeGroup (FreeMonoid.ofList (p ++ q)) =
      wordToFreeGroup (FreeMonoid.ofList p) * wordToFreeGroup (FreeMonoid.ofList q) := by
  rw [FreeMonoid.ofList_append, map_mul]

/-- The value in the free group of the one-letter word `[s]` is the value of the letter `s`. -/
theorem wordToFreeGroup_ofList_singleton (s : α ⊕ α) :
    wordToFreeGroup (FreeMonoid.ofList [s]) = letterToFreeGroup s := by
  simp [wordToFreeGroup]

/-- The value in the free group of `s :: p` is the value of `s` times the value of `p`. -/
theorem wordToFreeGroup_ofList_cons (s : α ⊕ α) (p : List (α ⊕ α)) :
    wordToFreeGroup (FreeMonoid.ofList (s :: p)) =
      letterToFreeGroup s * wordToFreeGroup (FreeMonoid.ofList p) := by
  rw [← List.singleton_append, wordToFreeGroup_ofList_append, wordToFreeGroup_ofList_singleton]

/-- The empty word lies in `Δ`. -/
theorem nil_mem_freeGroupIdentityLanguage : [] ∈ freeGroupIdentityLanguage α := by
  change wordToFreeGroup (FreeMonoid.ofList []) = 1
  simp

/-- `Δ` is closed under concatenation. -/
theorem append_mem_freeGroupIdentityLanguage {u u' : List (α ⊕ α)}
    (hu : u ∈ freeGroupIdentityLanguage α) (hu' : u' ∈ freeGroupIdentityLanguage α) :
    u ++ u' ∈ freeGroupIdentityLanguage α := by
  change wordToFreeGroup (FreeMonoid.ofList (u ++ u')) = 1
  rw [wordToFreeGroup_ofList_append, hu, hu', one_mul]

/-- If `u u' ∈ Δ` and `u ∈ Δ`, then `u' ∈ Δ`. -/
theorem mem_freeGroupIdentityLanguage_of_append_left {u u' : List (α ⊕ α)}
    (h : u ++ u' ∈ freeGroupIdentityLanguage α) (hu : u ∈ freeGroupIdentityLanguage α) :
    u' ∈ freeGroupIdentityLanguage α := by
  change wordToFreeGroup (FreeMonoid.ofList (u ++ u')) = 1 at h
  rwa [wordToFreeGroup_ofList_append, hu, one_mul] at h

/-- Multiplying `g` on the right by a letter appends a letter to the reduced word of `g` or
cancels its last letter; in either case one of the two reduced words is a prefix of the other. -/
theorem toWord_mul_letterToFreeGroup_prefix_or [DecidableEq α] (g : FreeGroup α) (s : α ⊕ α) :
    (g * letterToFreeGroup s).toWord <+: g.toWord ∨
      g.toWord <+: (g * letterToFreeGroup s).toWord := by
  rw [letterToFreeGroup_eq_mk]
  obtain ⟨a, b⟩ := letterToPair s
  have hg : g * FreeGroup.mk [(a, b)] = FreeGroup.mk (g.toWord ++ [(a, b)]) := by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
  rw [hg, FreeGroup.toWord_mk]
  have hr : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
  by_cases hlast : g.toWord.getLast? = some (a, !b)
  · left
    obtain ⟨r', hr'⟩ := List.getLast?_eq_some_iff.mp hlast
    have hstep : FreeGroup.Red (r' ++ [(a, !b), (a, b)]) r' := by
      have := FreeGroup.Red.Step.not (L₁ := r') (L₂ := []) (x := a) (b := !b)
      rw [Bool.not_not, List.append_nil] at this
      exact Relation.ReflTransGen.single this
    rw [hr', List.append_assoc, List.singleton_append, FreeGroup.reduce.eq_of_red hstep,
      (hr.infix (hr' ▸ List.infix_append [] r' [(a, !b)])).reduce_eq]
    exact List.prefix_append _ _
  · right
    have hred : FreeGroup.IsReduced (g.toWord ++ [(a, b)]) := by
      refine List.isChain_append.mpr ⟨hr, List.isChain_singleton _, ?_⟩
      rintro ⟨c, d⟩ hc ⟨c', d'⟩ hc' rfl
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, Prod.mk.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      by_contra hd
      rw [Option.mem_def] at hc
      apply hlast
      rw [hc]
      cases b <;> cases d <;> simp_all
    rw [hred.reduce_eq]
    exact List.prefix_append _ _

/-- A nonempty prefix of a list has the same first element as the list. -/
theorem head?_eq_of_prefix {β : Type*} {l₁ l₂ : List β} (h : l₁ <+: l₂) (hl : l₁ ≠ []) :
    l₁.head? = l₂.head? := by
  obtain ⟨r, rfl⟩ := h
  cases l₁ with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

/-- A nonempty proper prefix of a word of `G_t` does not evaluate to `1`. -/
theorem toWord_ne_nil_of_mem_primeWords [DecidableEq α] {t : α ⊕ α} {w p : List (α ⊕ α)}
    (hw : w ∈ primeWords t) (hp : p <+: w) (hp₀ : p ≠ []) (hpw : p ≠ w) :
    (wordToFreeGroup (FreeMonoid.ofList p)).toWord ≠ [] := by
  obtain ⟨hwΔ, -, hprime⟩ := hw
  obtain ⟨r, rfl⟩ := hp
  intro h
  have hpΔ : p ∈ freeGroupIdentityLanguage α := FreeGroup.toWord_eq_nil_iff.mp h
  have hr : r ≠ [] := by
    rintro rfl
    exact hpw (List.append_nil p).symm
  exact hprime p hpΔ r (mem_freeGroupIdentityLanguage_of_append_left hwΔ hpΔ) hp₀ hr rfl

/-- For `w ∈ G_t`, the reduced word in the free group of every nonempty proper prefix `p` of `w`
begins with the reduced letter of `t`: the walk of `w` in the Cayley tree stays in the `t`-branch
until it returns to `1` at its end (Example 6.6.8, p. 206). -/
@[enumerative_combinatorics "lem_6_6_p206_prime_prefix_head"]
theorem head_toWord_wordToFreeGroup_of_mem_primeWords [DecidableEq α] {t : α ⊕ α}
    {w p : List (α ⊕ α)} (hw : w ∈ primeWords t) (hp : p <+: w) (hp₀ : p ≠ []) (hpw : p ≠ w) :
    (wordToFreeGroup (FreeMonoid.ofList p)).toWord.head? =
      (letterToFreeGroup t).toWord.head? := by
  induction p using List.reverseRecOn with
  | nil => exact absurd rfl hp₀
  | append_singleton q s ih =>
    obtain ⟨v, rfl⟩ := hw.2.1
    rcases eq_or_ne q [] with rfl | hq
    · obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hp
      rw [List.nil_append, wordToFreeGroup_ofList_singleton]
    · have hqp : q <+: t :: v := (List.prefix_append q [s]).trans hp
      have hqw : q ≠ t :: v := by
        rintro rfl
        simpa using hp.length_le
      rw [← ih hqp hq hqw, wordToFreeGroup_ofList_append, wordToFreeGroup_ofList_singleton]
      have h₁ := toWord_ne_nil_of_mem_primeWords hw hp hp₀ hpw
      have h₂ := toWord_ne_nil_of_mem_primeWords hw hqp hq hqw
      rw [wordToFreeGroup_ofList_append, wordToFreeGroup_ofList_singleton] at h₁
      rcases toWord_mul_letterToFreeGroup_prefix_or (wordToFreeGroup (FreeMonoid.ofList q)) s
        with h | h
      · exact head?_eq_of_prefix h h₁
      · exact (head?_eq_of_prefix h h₂).symm

/-- Every word `w ∈ G_t` ends in `t̄` (Example 6.6.8, p. 206). -/
@[enumerative_combinatorics "lem_6_6_p206_prime_ends_bar"]
theorem getLast?_eq_swap_of_mem_primeWords {t : α ⊕ α} {w : List (α ⊕ α)}
    (hw : w ∈ primeWords t) : w.getLast? = some t.swap := by
  classical
  obtain ⟨v, rfl⟩ := hw.2.1
  obtain ⟨p, s, hps⟩ : ∃ p s, t :: v = p ++ [s] :=
    ⟨(t :: v).dropLast, (t :: v).getLast (List.cons_ne_nil _ _),
      (List.dropLast_append_getLast _).symm⟩
  rw [hps, List.getLast?_append, List.getLast?_singleton, Option.some_or]
  have hΔ : wordToFreeGroup (FreeMonoid.ofList p) * letterToFreeGroup s = 1 := by
    rw [← wordToFreeGroup_ofList_singleton, ← wordToFreeGroup_ofList_append, ← hps]
    exact hw.1
  rcases eq_or_ne p [] with rfl | hp
  · rw [List.nil_append, List.cons_eq_cons] at hps
    obtain ⟨rfl, -⟩ := hps
    simp [letterToFreeGroup_ne_one] at hΔ
  · have hpre : p <+: t :: v := hps ▸ List.prefix_append p [s]
    have hpw : p ≠ t :: v := by
      intro h
      rw [h] at hps
      simpa using congrArg List.length hps
    have h₁ := head_toWord_wordToFreeGroup_of_mem_primeWords hw hpre hp hpw
    rw [mul_eq_one_iff_eq_inv.mp hΔ, ← letterToFreeGroup_swap, toWord_letterToFreeGroup,
      toWord_letterToFreeGroup] at h₁
    rw [← letterToPair_injective (Option.some.inj h₁), Sum.swap_swap]

/-- Every nonempty word of `Δ` is `u g` with `u ∈ Δ` and `g` in some `G_t`. -/
theorem exists_append_mem_primeWords (w : List (α ⊕ α)) (hw : w ∈ freeGroupIdentityLanguage α)
    (hne : w ≠ []) :
    ∃ u g t, u ∈ freeGroupIdentityLanguage α ∧ g ∈ primeWords t ∧ w = u ++ g := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    obtain ⟨t, v, rfl⟩ := List.exists_cons_of_ne_nil hne
    by_cases hp : t :: v ∈ primeWords t
    · exact ⟨[], t :: v, t, nil_mem_freeGroupIdentityLanguage, hp, rfl⟩
    · obtain ⟨a, ha, b, hb, ha₀, hb₀, hab⟩ : ∃ a ∈ freeGroupIdentityLanguage α,
          ∃ b ∈ freeGroupIdentityLanguage α, a ≠ [] ∧ b ≠ [] ∧ t :: v = a ++ b := by
        by_contra hc
        exact hp ⟨hw, ⟨v, rfl⟩, fun a ha b hb ha₀ hb₀ hab => hc ⟨a, ha, b, hb, ha₀, hb₀, hab⟩⟩
      have hlen : b.length < n := by
        rw [← hn, hab, List.length_append]
        have := List.length_pos_of_ne_nil ha₀
        omega
      obtain ⟨u, g, s, hu, hg, rfl⟩ := ih b.length hlen b hb hb₀ rfl
      exact ⟨a ++ u, g, s, append_mem_freeGroupIdentityLanguage ha hu, hg, by
        rw [hab, List.append_assoc]⟩

/-- If `u₁ g₁ = u₂ g₂` with `u₁ ∈ Δ`, `g₁ ∈ G_s`, `g₂ ∈ G_t` and `u₁` a prefix of `u₂`, then
`u₁ = u₂`. -/
theorem eq_of_prefix_of_append_eq_append {s t : α ⊕ α} {u₁ g₁ u₂ g₂ : List (α ⊕ α)}
    (hu₁ : u₁ ∈ freeGroupIdentityLanguage α) (hg₁ : g₁ ∈ primeWords s) (hg₂ : g₂ ∈ primeWords t)
    (h : u₁ ++ g₁ = u₂ ++ g₂) (hu₂ : u₂ ∈ freeGroupIdentityLanguage α) (hp : u₁ <+: u₂) :
    u₁ = u₂ := by
  obtain ⟨m, rfl⟩ := hp
  rw [List.append_assoc, List.append_cancel_left_eq] at h
  rcases eq_or_ne m [] with rfl | hm
  · exact (List.append_nil u₁).symm
  · obtain ⟨v, rfl⟩ := hg₂.2.1
    exact absurd h (hg₁.2.2 m (mem_freeGroupIdentityLanguage_of_append_left hu₂ hu₁) _ hg₂.1 hm
      (List.cons_ne_nil _ _))

/-- Unique factorization in `Δ`: every nonempty word `w ∈ Δ` is `w = u g` for exactly one pair
`(u, g)` with `u ∈ Δ` and `g ∈ G_t` for some letter `t` (`g` is the last prime factor of `w`;
Example 6.6.8, p. 206). -/
@[enumerative_combinatorics "lem_6_6_p206_delta_unique_factorization"]
theorem existsUnique_append_mem_primeWords {w : List (α ⊕ α)}
    (hw : w ∈ freeGroupIdentityLanguage α) (hne : w ≠ []) :
    ∃! p : List (α ⊕ α) × List (α ⊕ α), p.1 ∈ freeGroupIdentityLanguage α ∧
      (∃ t, p.2 ∈ primeWords t) ∧ w = p.1 ++ p.2 := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨u, g, t, hu, hg, rfl⟩ := exists_append_mem_primeWords w hw hne
    exact ⟨(u, g), hu, ⟨t, hg⟩, rfl⟩
  · rintro ⟨u₁, g₁⟩ ⟨u₂, g₂⟩ ⟨hu₁, ⟨t₁, hg₁⟩, h₁⟩ ⟨hu₂, ⟨t₂, hg₂⟩, h₂⟩
    dsimp only at hu₁ hg₁ h₁ hu₂ hg₂ h₂
    have h : u₁ ++ g₁ = u₂ ++ g₂ := h₁.symm.trans h₂
    obtain rfl : u₁ = u₂ := by
      rcases List.prefix_or_prefix_of_prefix (h₁ ▸ List.prefix_append u₁ g₁)
          (h₂ ▸ List.prefix_append u₂ g₂) with hp | hp
      · exact eq_of_prefix_of_append_eq_append hu₁ hg₁ hg₂ h hu₂ hp
      · exact (eq_of_prefix_of_append_eq_append hu₂ hg₂ hg₁ h.symm hu₁ hp).symm
    rw [List.append_cancel_left h]

/-- A word `v` lies in `B_t` if and only if `v ∈ Δ` and no prefix of `v` evaluates to `t̄` in the
free group (Example 6.6.8, p. 206). -/
@[enumerative_combinatorics "lem_6_6_p206_branch_words_iff"]
theorem mem_branchWords_iff {t : α ⊕ α} {v : List (α ⊕ α)} :
    v ∈ branchWords t ↔ v ∈ freeGroupIdentityLanguage α ∧
      ∀ p, p <+: v → wordToFreeGroup (FreeMonoid.ofList p) ≠ letterToFreeGroup t.swap := by
  have hval : ∀ p : List (α ⊕ α), (t :: p ∈ freeGroupIdentityLanguage α ↔
      wordToFreeGroup (FreeMonoid.ofList p) = letterToFreeGroup t.swap) := fun p => by
    change wordToFreeGroup (FreeMonoid.ofList (t :: p)) = 1 ↔ _
    rw [wordToFreeGroup_ofList_cons, letterToFreeGroup_swap, mul_eq_one_iff_eq_inv']
  have hconj : t :: (v ++ [t.swap]) ∈ freeGroupIdentityLanguage α ↔
      v ∈ freeGroupIdentityLanguage α := by
    change wordToFreeGroup (FreeMonoid.ofList (t :: (v ++ [t.swap]))) = 1 ↔
      wordToFreeGroup (FreeMonoid.ofList v) = 1
    rw [wordToFreeGroup_ofList_cons, wordToFreeGroup_ofList_append,
      wordToFreeGroup_ofList_singleton, letterToFreeGroup_swap, ← mul_assoc, conj_eq_one_iff]
  constructor
  · intro (hv : t :: (v ++ [t.swap]) ∈ primeWords t)
    refine ⟨hconj.mp hv.1, ?_⟩
    rintro p ⟨r, rfl⟩ hp
    have htp : t :: p ∈ freeGroupIdentityLanguage α := (hval p).mpr hp
    rw [show t :: (p ++ r ++ [t.swap]) = (t :: p) ++ (r ++ [t.swap]) by simp] at hv
    exact hv.2.2 _ htp _ (mem_freeGroupIdentityLanguage_of_append_left hv.1 htp)
      (List.cons_ne_nil _ _) (by simp) rfl
  · rintro ⟨hv, hpre⟩
    refine ⟨hconj.mpr hv, ⟨_, rfl⟩, ?_⟩
    intro u hu u' hu' hu₀ hu'₀ heq
    obtain ⟨t', p, rfl⟩ := List.exists_cons_of_ne_nil hu₀
    obtain ⟨u'', x, rfl⟩ : ∃ u'' x, u' = u'' ++ [x] :=
      ⟨u'.dropLast, u'.getLast hu'₀, (List.dropLast_append_getLast hu'₀).symm⟩
    rw [List.cons_append, List.cons_eq_cons, ← List.append_assoc] at heq
    obtain ⟨rfl, heq⟩ := heq
    obtain ⟨rfl, -⟩ := List.append_inj' heq rfl
    exact hpre p (List.prefix_append p u'') ((hval p).mp hu)

end EnumerativeCombinatorics
