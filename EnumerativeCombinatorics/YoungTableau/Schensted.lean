/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.GreeneTheorem
public import EnumerativeCombinatorics.SymmetricFunction.CauchyIdentity
public import EnumerativeCombinatorics.YoungTableau.PartitionYoungDiagram
public import EnumerativeCombinatorics.YoungTableau.RowColumnInsertion
public import EnumerativeCombinatorics.SymmetricFunction.QuasiSymmetric.RSKDescent

/-!
# Schensted's theorem and decreasing subsequences

## Longest increasing subsequences and the first row of RSK

Schensted's description of the first row of the insertion tableau, from Section 7.23 of
Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 386-387: the first row of `P`
for `w →RSK (P, Q)` is `r_1(w), …, r_{is(w)}(w)` (Proposition 7.23.10), so the first part of
`sh(w)` is `is(w)` (Corollary 7.23.11), and the number of `w ∈ 𝔖_n` with `is(w) = p` is
`∑_{λ ⊢ n, λ_1 = p} (f^λ)²` (Corollary 7.23.12).

A permutation `w : Equiv.Perm (Fin n)` is read as the word `w 0, …, w (n - 1)` with values
`0, …, n - 1`, the book's `w_1 ⋯ w_n` with values `1, …, n`, each shifted down by one.

## Decreasing subsequences and the shape of a permutation

The conjugate shape `sh(w)'` and unions of decreasing subsequences (Theorem 7.23.17), the
number `g_{p,q}(n)` of permutations with `is(w) = p` and `ds(w) = q` (Corollary 7.23.18), and
its refinement by the descent sets of `w` and `w⁻¹` (Proposition 7.23.20) (Stanley,
*Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), Section 7.23, pp. 389-390).

### Conventions

* A permutation `w : Equiv.Perm (Fin n)` is the word `w 0, …, w (n - 1)` with values
  `0, …, n - 1` (the book's `w_1 ⋯ w_n` with values `1, …, n`).
* For `λ = sh(w)` (`rskShape w`), the book's `λ'_j` is `(rskShape w).colLen (j - 1)`; for a
  partition `μ ⊢ n`, `μ_1` is `partitionPart μ 0` and `μ'_1` is
  `partitionPart (partitionConjugate μ) 0`.
* The book's `x_i`, `y_j` are `X (Sum.inl (i - 1))`, `X (Sum.inr (j - 1))` of
  `MvPowerSeries (ℕ ⊕ ℕ) R`; `xVars R f * yVars R g` is `f(x) g(y)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset
open scoped List

/-! ### The first row under row insertion -/

/-- Bumping `x` into a row `r`: `x` replaces the entry at the first position `p` whose entry
exceeds `x`, or is appended when there is none. -/
theorem exists_rowBump_fst (r : List ℕ) (x : ℕ) :
    ∃ p ≤ r.length, (∀ j (hj : j < r.length), j < p → r[j] ≤ x) ∧
      (∀ hp : p < r.length, x < r[p]) ∧
      (rowBump r x).1 = if p < r.length then r.set p x else r ++ [x] := by
  induction r with
  | nil => exact ⟨0, le_rfl, fun j _ hj => absurd hj (by omega), fun h => absurd h (by simp),
      by simp [rowBump, rowBumpBy]⟩
  | cons a r ih =>
    by_cases hxa : x < a
    · refine ⟨0, by simp, fun j _ hj => absurd hj (by omega), fun _ => hxa, ?_⟩
      simp [rowBump, rowBumpBy, rskLt, hxa]
    · obtain ⟨p, hp, h1, h2, h3⟩ := ih
      refine ⟨p + 1, by simp; omega, ?_, ?_, ?_⟩
      · intro j hj hjp
        rcases j with _ | j
        · simpa using hxa
        · simpa using h1 j (by simpa using hj) (by omega)
      · intro hp'
        simpa using h2 (by simpa using hp')
      · have : (rowBump (a :: r) x).1 = a :: (rowBump r x).1 := by
          simp [rowBump, rowBumpBy, rskLt, hxa]
        rw [this, h3]
        by_cases hpr : p < r.length <;> simp [hpr]

/-- The first row of `T ← x` is the first row of `T` with `x` bumped into it. -/
theorem headD_rowInsert (T : List (List ℕ)) (x : ℕ) :
    (rowInsert T x).headD [] = (rowBump (T.headD []) x).1 := by
  cases T with
  | nil => simp [rowInsert, rowInsertBy, rowBump]
  | cons r rs =>
    simp only [rowInsert, rowInsertBy, rowBump, List.headD_cons]
    rcases rowBumpBy rskLt r x with ⟨r', _ | b⟩ <;> simp

/-- The entries of the row `r'` obtained by bumping `x` into `r`, position by position. -/
theorem exists_rowBump_fst_getElem (r : List ℕ) (x : ℕ) :
    ∃ p ≤ r.length, (∀ j (hj : j < r.length), j < p → r[j] ≤ x) ∧
      (∀ hp : p < r.length, x < r[p]) ∧
      (rowBump r x).1.length = max r.length (p + 1) ∧
      ∀ i (hi : i < (rowBump r x).1.length),
        (i = p → (rowBump r x).1[i] = x) ∧
          ∀ h : i < r.length, i ≠ p → (rowBump r x).1[i] = r[i] := by
  obtain ⟨p, hp, h1, h2, h3⟩ := exists_rowBump_fst r x
  refine ⟨p, hp, h1, h2, ?_, ?_⟩
  · rw [h3]
    split_ifs with h <;> simp <;> omega
  · intro i hi
    simp only [h3] at hi ⊢
    by_cases hpr : p < r.length
    · simp only [hpr, if_true, List.getElem_set]
      exact ⟨fun h => by simp [h], fun _ h => by simp [Ne.symm h]⟩
    · have hpe : p = r.length := by omega
      simp only [hpr, if_false]
      refine ⟨fun h => ?_, fun h _ => ?_⟩
      · subst h; simp [hpe]
      · simp [List.getElem_append_left h]

/-- The last entry of an increasing list exceeds all the others. -/
theorem lt_of_pairwise_append_singleton {s : List ℕ} {y b : ℕ}
    (h : (s ++ [y]).Pairwise (· < ·)) (hb : b ∈ s) : b < y := by
  rw [List.pairwise_append] at h
  exact h.2.2 b hb y (by simp)

/-- A row `r'` obtained from the increasing row `r` by putting `x` at position `p`, where `x`
exceeds the entries before `p` and is exceeded by those from `p` on, is increasing. -/
private theorem pairwise_of_bumped {r r' : List ℕ} {p x : ℕ} (hA : r.Pairwise (· < ·))
    (hp : p ≤ r.length) (hlen : r'.length = max r.length (p + 1))
    (hlt : ∀ j (hj : j < r.length), j < p → r[j] < x)
    (hgt : ∀ j (hj : j < r.length), p ≤ j → x < r[j])
    (hrp : ∀ h : p < r'.length, r'[p] = x)
    (hri : ∀ i (hi : i < r.length) (hi' : i < r'.length), i ≠ p → r'[i] = r[i]) :
    r'.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  by_cases hip : i = p
  · subst hip
    rw [hrp, hri j (by omega) hj (by omega)]
    exact hgt j (by omega) hij.le
  · have hir : i < r.length := by omega
    rw [hri i hir hi hip]
    by_cases hjp : j = p
    · subst hjp
      rw [hrp]
      exact hlt i hir hij
    · rw [hri j (by omega) hj hjp]
      exact List.pairwise_iff_getElem.mp hA i j hir (by omega) hij

/-- Each entry of the bumped row `r'` ends an increasing subsequence of `u ++ [x]` of the
right length. -/
private theorem exists_sublist_of_bumped {u r r' : List ℕ} {p x : ℕ} (hp : p ≤ r.length)
    (hlen : r'.length = max r.length (p + 1))
    (hB : ∀ i (hi : i < r.length), ∃ s : List ℕ, s.length = i ∧ s ++ [r[i]] <+ u ∧
      (s ++ [r[i]]).Pairwise (· < ·))
    (hlt : ∀ j (hj : j < r.length), j < p → r[j] < x)
    (hrp : ∀ h : p < r'.length, r'[p] = x)
    (hri : ∀ i (hi : i < r.length) (hi' : i < r'.length), i ≠ p → r'[i] = r[i]) :
    ∀ i (hi : i < r'.length), ∃ s : List ℕ, s.length = i ∧
      s ++ [r'[i]] <+ u ++ [x] ∧ (s ++ [r'[i]]).Pairwise (· < ·) := by
  intro i hi
  by_cases hip : i = p
  · subst hip
    rw [hrp]
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      exact ⟨[], rfl, by simp, by simp⟩
    · obtain ⟨s, hs, hsub, hpw⟩ := hB (i - 1) (by omega)
      have hlast : r[i - 1] < x := hlt (i - 1) (by omega) (by omega)
      refine ⟨s ++ [r[i - 1]], by simp; omega, hsub.append (List.Sublist.refl _), ?_⟩
      rw [List.pairwise_append]
      refine ⟨hpw, by simp, ?_⟩
      intro b hb c hc
      simp only [List.mem_singleton] at hc
      subst hc
      rw [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact (lt_of_pairwise_append_singleton hpw hb).trans hlast
      · exact hlast
  · have hir : i < r.length := by omega
    obtain ⟨s, hs, hsub, hpw⟩ := hB i hir
    rw [hri i hir hi hip]
    exact ⟨s, hs, hsub.trans (List.sublist_append_left _ _), hpw⟩

/-- Every increasing subsequence `s ++ [y]` of `u ++ [x]` has `r'[s.length] ≤ y` for the
bumped row `r'`. -/
private theorem exists_le_of_bumped {u r r' : List ℕ} {p x : ℕ} (hp : p ≤ r.length)
    (hlen : r'.length = max r.length (p + 1))
    (hC : ∀ s y, s ++ [y] <+ u → (s ++ [y]).Pairwise (· < ·) →
      ∃ h : s.length < r.length, r[s.length] ≤ y)
    (hlt : ∀ j (hj : j < r.length), j < p → r[j] < x)
    (hgt : ∀ j (hj : j < r.length), p ≤ j → x < r[j])
    (hrp : ∀ h : p < r'.length, r'[p] = x)
    (hri : ∀ i (hi : i < r.length) (hi' : i < r'.length), i ≠ p → r'[i] = r[i]) :
    ∀ s y, s ++ [y] <+ u ++ [x] → (s ++ [y]).Pairwise (· < ·) →
      ∃ h : s.length < r'.length, r'[s.length] ≤ y := by
  intro s y hsub hpw
  obtain ⟨l₁, l₂, heq, hl₁, hl₂⟩ := List.sublist_append_iff.mp hsub
  rcases List.sublist_singleton.mp hl₂ with rfl | rfl
  · rw [List.append_nil] at heq
    rw [← heq] at hl₁
    obtain ⟨hs, hle⟩ := hC s y hl₁ hpw
    by_cases hsp : s.length = p
    · subst hsp
      refine ⟨by omega, ?_⟩
      rw [hrp]
      exact ((hgt _ hs le_rfl).trans_le hle).le
    · exact ⟨by omega, (hri _ hs (by omega) hsp).trans_le hle⟩
  · obtain ⟨rfl, rfl⟩ : s = l₁ ∧ y = x := by simpa using List.append_inj' heq rfl
    rcases List.eq_nil_or_concat s with rfl | ⟨s₀, z, rfl⟩
    · refine ⟨by simp; omega, ?_⟩
      simp only [List.length_nil]
      by_cases hp0 : p = 0
      · subst hp0
        rw [hrp]
      · rw [hri 0 (by omega) (by omega) (Ne.symm hp0)]
        exact (hlt 0 (by omega) (by omega)).le
    · rw [List.concat_eq_append] at hpw hl₁ ⊢
      have hzx : z < y := lt_of_pairwise_append_singleton hpw (by simp)
      obtain ⟨hs₀, hle₀⟩ := hC s₀ z hl₁ (List.Pairwise.sublist (List.sublist_append_left _ _) hpw)
      have hs₀p : s₀.length < p :=
        not_le.mp fun h => (hgt _ hs₀ h).not_ge (hle₀.trans hzx.le)
      simp only [List.length_append, List.length_singleton]
      refine ⟨by omega, ?_⟩
      by_cases hsp : s₀.length + 1 = p
      · subst hsp
        rw [hrp]
      · rw [hri _ (by omega) (by omega) hsp]
        exact (hlt _ (by omega) (by omega)).le

/-- One step of patience sorting: if the row `r` records, for each length `i + 1`, the least
last value of an increasing subsequence of `u` of that length, then bumping a new letter `x`
into `r` does the same for `u ++ [x]`. -/
theorem patience_step {u r : List ℕ} {x : ℕ} (hx : x ∉ u)
    (hA : r.Pairwise (· < ·))
    (hB : ∀ i (hi : i < r.length), ∃ s : List ℕ, s.length = i ∧ s ++ [r[i]] <+ u ∧
      (s ++ [r[i]]).Pairwise (· < ·))
    (hC : ∀ s y, s ++ [y] <+ u → (s ++ [y]).Pairwise (· < ·) →
      ∃ h : s.length < r.length, r[s.length] ≤ y) :
    (rowBump r x).1.Pairwise (· < ·) ∧
    (∀ i (hi : i < (rowBump r x).1.length), ∃ s : List ℕ, s.length = i ∧
      s ++ [(rowBump r x).1[i]] <+ u ++ [x] ∧ (s ++ [(rowBump r x).1[i]]).Pairwise (· < ·)) ∧
    (∀ s y, s ++ [y] <+ u ++ [x] → (s ++ [y]).Pairwise (· < ·) →
      ∃ h : s.length < (rowBump r x).1.length, (rowBump r x).1[s.length] ≤ y) := by
  obtain ⟨p, hp, h1, h2, hlen, hget⟩ := exists_rowBump_fst_getElem r x
  have hlt : ∀ j (hj : j < r.length), j < p → r[j] < x := by
    intro j hj hjp
    obtain ⟨s, -, hs, -⟩ := hB j hj
    refine (h1 j hj hjp).lt_of_ne fun h => hx ?_
    rw [← h]
    exact hs.subset (by simp)
  have hgt : ∀ j (hj : j < r.length), p ≤ j → x < r[j] := by
    intro j hj hpj
    rcases hpj.eq_or_lt with rfl | h
    · exact h2 hj
    · exact (h2 (by omega)).trans (List.pairwise_iff_getElem.mp hA p j (by omega) hj h)
  have hrp : ∀ h : p < (rowBump r x).1.length, (rowBump r x).1[p] = x :=
    fun h => (hget p h).1 rfl
  have hri : ∀ i (hi : i < r.length) (hi' : i < (rowBump r x).1.length), i ≠ p →
      (rowBump r x).1[i] = r[i] := fun i hi hi' hip => (hget i hi').2 hi hip
  exact ⟨pairwise_of_bumped hA hp hlen hlt hgt hrp hri,
    exists_sublist_of_bumped hp hlen hB hlt hrp hri,
    exists_le_of_bumped hp hlen hC hlt hgt hrp hri⟩

/-- **Patience sorting.** For a word `u` with distinct letters, the first row `r` of its
insertion tableau is increasing, and its entry `r[i]` is the least last value of an increasing
subsequence of `u` of length `i + 1`: some such subsequence ends in `r[i]`, and every increasing
subsequence `s ++ [y]` of `u` has `s.length < r.length` and `r[s.length] ≤ y`. -/
theorem headD_insertWord_spec {u : List ℕ} (hu : u.Nodup) :
    ((insertWord u).headD []).Pairwise (· < ·) ∧
    (∀ i (hi : i < ((insertWord u).headD []).length), ∃ s : List ℕ, s.length = i ∧
      s ++ [((insertWord u).headD [])[i]] <+ u ∧
      (s ++ [((insertWord u).headD [])[i]]).Pairwise (· < ·)) ∧
    (∀ s y, s ++ [y] <+ u → (s ++ [y]).Pairwise (· < ·) →
      ∃ h : s.length < ((insertWord u).headD []).length,
        ((insertWord u).headD [])[s.length] ≤ y) := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [insertWord], fun i hi => absurd hi (by simp [insertWord]), ?_⟩
    intro s y h _
    simp at h
  | append_singleton u x ih =>
    rw [List.nodup_append] at hu
    obtain ⟨hA, hB, hC⟩ := ih hu.1
    have hx : x ∉ u := fun h => hu.2.2 x h x (by simp) rfl
    have hins : insertWord (u ++ [x]) = rowInsert (insertWord u) x := by
      simp [insertWord, List.foldl_append]
    rw [hins, headD_rowInsert]
    exact patience_step hx hA hB hC

/-! ### Increasing subsequences as sublists -/

/-- The values of a word at strictly increasing positions form a sublist of the word. -/
theorem ofFn_comp_sublist_ofFn {m n : ℕ} (v : Fin n → ℕ) {f : Fin m → Fin n}
    (hf : StrictMono f) : List.ofFn (v ∘ f) <+ List.ofFn v := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨OrderEmbedding.ofStrictMono
    (fun i => Fin.cast (by simp) (f (Fin.cast (by simp) i))) ?_, ?_⟩
  · exact fun _ _ hab => hf hab
  · intro i
    simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp]
    rfl

/-- A sublist of a word is its values at strictly increasing positions. -/
theorem exists_strictMono_of_sublist_ofFn {n : ℕ} (v : Fin n → ℕ) {t : List ℕ}
    (h : t <+ List.ofFn v) :
    ∃ f : Fin t.length → Fin n, StrictMono f ∧ ∀ j, t.get j = v (f j) := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  refine ⟨fun j => Fin.cast (by simp) (e j), ?_, ?_⟩
  · exact fun _ _ hab => e.strictMono hab
  · intro j
    rw [he j]
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    rfl

/-- Appending a larger value to a strictly increasing map on `Fin (m + 1)` keeps it strictly
increasing. -/
theorem strictMono_fin_snoc {α : Type*} [Preorder α] {m : ℕ} {g : Fin (m + 1) → α}
    (hg : StrictMono g) {a : α} (ha : g (Fin.last m) < a) :
    StrictMono (Fin.snoc g a : Fin (m + 2) → α) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
    exact ha
  | cast j =>
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hg Fin.castSucc_lt_succ

section Perm

variable {n : ℕ} (w : Equiv.Perm (Fin n))

/-- A witness of an increasing subsequence of length `l + 1` ending at `k` bounds
`lisEndingAt w k` from below. -/
theorem le_lisEndingAt {l : ℕ} {k : Fin n} {f : Fin (l + 1) → Fin n} (hf : StrictMono f)
    (hwf : StrictMono (⇑w ∘ f)) (hk : f (Fin.last l) = k) : l + 1 ≤ lisEndingAt (⇑w) k := by
  have hl : l + 1 ≤ n := by simpa using Fintype.card_le_of_injective f hf.injective
  unfold lisEndingAt
  exact Nat.succ_le_succ (Nat.le_findGreatest (by omega) ⟨f, hf, hwf, hk⟩)

/-- `lisEndingAt w k` is the length of an increasing subsequence ending at `k`. -/
theorem exists_of_lisEndingAt (k : Fin n) :
    ∃ l, lisEndingAt (⇑w) k = l + 1 ∧ ∃ f : Fin (l + 1) → Fin n,
      StrictMono f ∧ StrictMono (⇑w ∘ f) ∧ f (Fin.last l) = k := by
  classical
  refine ⟨_, rfl, ?_⟩
  refine Nat.findGreatest_spec (P := fun l => ∃ f : Fin (l + 1) → Fin n,
    StrictMono f ∧ StrictMono (⇑w ∘ f) ∧ f (Fin.last l) = k) (m := 0) (Nat.zero_le _) ?_
  exact ⟨fun _ => k, Subsingleton.strictMono (α := Fin 1) _,
    Subsingleton.strictMono (α := Fin 1) _, rfl⟩

/-- An increasing sublist of the word of `w` is an increasing subsequence of `w`. -/
theorem exists_of_sublist_ofFn_perm {t : List ℕ}
    (h : t <+ List.ofFn fun j => ((w j : Fin n) : ℕ)) (ht : t.Pairwise (· < ·)) :
    ∃ f : Fin t.length → Fin n, StrictMono f ∧ StrictMono (⇑w ∘ f) ∧
      ∀ j, t.get j = ((w (f j) : Fin n) : ℕ) := by
  obtain ⟨f, hf, hfv⟩ := exists_strictMono_of_sublist_ofFn _ h
  refine ⟨f, hf, fun a b hab => ?_, hfv⟩
  have := List.pairwise_iff_get.mp ht a b hab
  rw [hfv a, hfv b] at this
  exact this

/-- An increasing subsequence `g` of `w` of length `l + 1` has `l < r.length` and
`r[l] ≤ w (g l)`, for `r` the first row of the insertion tableau of `w`. -/
theorem exists_lt_length_headD_insertWord {r : List ℕ}
    (hr : (insertWord (List.ofFn fun j => ((w j : Fin n) : ℕ))).headD [] = r)
    {l : ℕ} {g : Fin (l + 1) → Fin n} (hg : StrictMono g) (hwg : StrictMono (⇑w ∘ g)) :
    ∃ h : l < r.length, r[l] ≤ ((w (g (Fin.last l)) : Fin n) : ℕ) := by
  subst hr
  have hC := (headD_insertWord_spec (nodup_ofFn_perm w)).2.2
  have hsplit : (List.ofFn fun j : Fin l => ((w (g j.castSucc) : Fin n) : ℕ)) ++
      [((w (g (Fin.last l)) : Fin n) : ℕ)] =
      List.ofFn ((fun j => ((w j : Fin n) : ℕ)) ∘ g) := by
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  have h := hC _ _ (by rw [hsplit]; exact ofFn_comp_sublist_ofFn _ hg) (by
    rw [hsplit, List.pairwise_ofFn]
    intro a b hab
    exact hwg hab)
  simpa using h

/-- `is(w)` is the length of the first row of the insertion tableau of `w`. -/
theorem lisLength_eq_length_headD_insertWord :
    lisLength ⇑w = ((insertWord (List.ofFn fun j => ((w j : Fin n) : ℕ))).headD []).length := by
  obtain ⟨-, hB, -⟩ := headD_insertWord_spec (nodup_ofFn_perm w)
  set r := (insertWord (List.ofFn fun j => ((w j : Fin n) : ℕ))).headD [] with hr
  have hwit : r.length ≠ 0 → (r.length ≤ n ∧ HasIncreasingSubseq (⇑w) r.length) := by
    intro hne
    obtain ⟨s, hs, hsub, hpw⟩ := hB (r.length - 1) (by omega)
    have htl : (s ++ [r[r.length - 1]]).length = r.length := by simp; omega
    refine ⟨by simpa [htl] using hsub.length_le, ?_⟩
    obtain ⟨f, hf, hwf, -⟩ := exists_of_sublist_ofFn_perm w hsub hpw
    exact ⟨fun j => f (Fin.cast htl.symm j), fun a b hab => hf hab, fun a b hab => hwf hab⟩
  unfold lisLength
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun hne => (hwit hne).2, fun k hk hkn hP => ?_⟩
  · by_cases h0 : r.length = 0
    · omega
    · exact (hwit h0).1
  · obtain ⟨f, hf, hwf⟩ := hP
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hl, -⟩ := exists_lt_length_headD_insertWord w hr.symm (g := f) (fun a b h => hf a b h)
      (fun a b h => hwf a b h)
    omega

/-- If `w (f i)` is the entry `r[i]` of the first row `r` of the insertion tableau of `w`, for
an increasing subsequence `f` of `w` of length `i + 1`, then every `k` with
`lisEndingAt w k = i + 1` has `k ≤ f i`. -/
theorem le_of_lisEndingAt_eq {r : List ℕ}
    (hr : (insertWord (List.ofFn fun j => ((w j : Fin n) : ℕ))).headD [] = r)
    {i : ℕ} {f : Fin (i + 1) → Fin n} (hf : StrictMono f) (hwf : StrictMono (⇑w ∘ f))
    (hi : i < r.length) (hk0 : ((w (f (Fin.last i)) : Fin n) : ℕ) = r[i]) {k : Fin n}
    (hk : lisEndingAt (⇑w) k = i + 1) : k ≤ f (Fin.last i) := by
  obtain ⟨l, hl, g, hg, hwg, hgk⟩ := exists_of_lisEndingAt w k
  obtain rfl : l = i := by omega
  obtain ⟨_, hle⟩ := exists_lt_length_headD_insertWord w hr hg hwg
  rw [hgk] at hle
  by_contra! hlt
  have hne : ((w (f (Fin.last l)) : Fin n) : ℕ) ≠ ((w k : Fin n) : ℕ) :=
    fun h => hlt.ne (w.injective (Fin.val_injective h))
  have hwk : w (f (Fin.last l)) < w k := Fin.lt_def.mpr (by omega)
  have hsn : StrictMono (⇑w ∘ (Fin.snoc f k : Fin (l + 2) → Fin n)) := by
    rw [Fin.comp_snoc]
    exact strictMono_fin_snoc hwf hwk
  have := le_lisEndingAt w (strictMono_fin_snoc hf hlt) hsn (Fin.snoc_last _ _)
  omega

/-- `r_{i+1}(w)` is the entry `r[i]` of the first row `r` of the insertion tableau of `w`. -/
theorem rTerm_succ_eq_getElem_headD_insertWord (i : ℕ)
    (hi : i < ((insertWord (List.ofFn fun j => ((w j : Fin n) : ℕ))).headD []).length) :
    rTerm w (i + 1) =
      (((insertWord (List.ofFn fun j => ((w j : Fin n) : ℕ))).headD [])[i] : WithBot ℕ) := by
  obtain ⟨hA, hB, -⟩ := headD_insertWord_spec (nodup_ofFn_perm w)
  set r := (insertWord (List.ofFn fun j => ((w j : Fin n) : ℕ))).headD [] with hr
  obtain ⟨s, hs, hsub, hpw⟩ := hB i hi
  obtain ⟨f, hf, hwf, hfv⟩ := exists_of_sublist_ofFn_perm w hsub hpw
  have htl : (s ++ [r[i]]).length = i + 1 := by simp [hs]
  set f' : Fin (i + 1) → Fin n := fun j => f (Fin.cast htl.symm j)
  have hf' : StrictMono f' := fun a b h => hf h
  have hwf' : StrictMono (⇑w ∘ f') := fun a b h => hwf h
  set k0 := f' (Fin.last i)
  have hk0 : ((w k0 : Fin n) : ℕ) = r[i] := by
    have := hfv (Fin.cast htl.symm (Fin.last i))
    rw [← this]
    simp [List.getElem_append_right, hs]
  have hL0 : lisEndingAt (⇑w) k0 = i + 1 := by
    obtain ⟨l, hl, g, hg, hwg, hgk⟩ := exists_of_lisEndingAt w k0
    have hge := le_lisEndingAt w hf' hwf' rfl
    rw [hl] at hge ⊢
    by_contra hne
    obtain ⟨hlr, hle⟩ := exists_lt_length_headD_insertWord w hr.symm hg hwg
    rw [hgk, hk0] at hle
    have := List.pairwise_iff_getElem.mp hA i l hi hlr (by omega)
    omega
  unfold rTerm
  have hmx : (univ.filter fun k => lisEndingAt (⇑w) k = i + 1).max = (k0 : WithBot (Fin n)) :=
    le_antisymm (Finset.max_le fun k hk => WithBot.coe_le_coe.mpr
        (le_of_lisEndingAt_eq w hr.symm hf' hwf' hi hk0 (by simpa using hk)))
      (Finset.le_max (by simpa using hL0))
  rw [hmx, WithBot.map_coe, hk0]
  rfl

end Perm

/-! ### Proposition 7.23.10 and Corollary 7.23.11 -/

/-- **Proposition 7.23.10** (p. 386). For `w ∈ 𝔖_n` with `m = is(w)` and `w →RSK (P, Q)`, the
first row of `P` is `r_1(w), r_2(w), …, r_m(w)`; in particular each of `r_1(w), …, r_m(w)` is
defined. Values are shifted down by one on both sides. -/
@[enumerative_combinatorics "prop_7_23_10"]
theorem rsk_firstRow_eq_rTerm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ((rsk (permNatMatrix w)).1.headD []).map (fun v => (v : WithBot ℕ)) =
      (List.range (lisLength ⇑w)).map fun i => rTerm w (i + 1) := by
  have hcoe : ∀ l : List ℕ, l.map (fun v => (v : WithBot ℕ)) =
      l.map (fun v => ((v : ℕ) : WithBot ℕ)) := fun l => by
    simp [← List.map_eq_flatMap]
  rw [hcoe, rsk_permNatMatrix_fst, lisLength_eq_length_headD_insertWord]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [rTerm_succ_eq_getElem_headD_insertWord w i (by simpa using h1)]

/-- **Corollary 7.23.11** (p. 387). For `w ∈ 𝔖_n` with `w →RSK (P, Q)` and
`sh(P) = sh(Q) = λ = sh(w)`, the first part `λ_1` (Lean's row `0`) equals `is(w)`. -/
@[enumerative_combinatorics "cor_7_23_11"]
theorem rskShape_rowLen_zero {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (rskShape w).rowLen 0 = lisLength ⇑w := by
  rw [rskShape, rowLen_diagramOfRowLens (isDistinctTableau_rsk_permNatMatrix_fst w).2.2.1,
    lisLength_eq_length_headD_insertWord, ← rsk_permNatMatrix_fst]
  cases (rsk (permNatMatrix w)).1 <;> rfl

/-! ### Corollary 7.23.12 -/

/-- The Young diagram with the row lengths of `μ` is `μ`. -/
theorem diagramOfRowLens_rowLens (μ : YoungDiagram) : diagramOfRowLens μ.rowLens = μ := by
  have hs : ((μ.rowLens : Multiset ℕ).sort (· ≥ ·)) = μ.rowLens := by
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (List.sortedGE_iff_pairwise.mp μ.rowLens_sorted)
  unfold diagramOfRowLens
  conv_rhs => rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := μ)]
  congr 1

/-- If RSK sends `w` to `(P, Q)` with `P, Q` of shape `μ`, then `sh(w) = μ`. -/
theorem rskShape_eq_of_rsk_eq {n : ℕ} {w : Equiv.Perm (Fin n)} {μ : YoungDiagram}
    {P Q : SemistandardYoungTableau μ} (h : rsk (permNatMatrix w) = (ssytRows P, ssytRows Q)) :
    rskShape w = μ := by
  unfold rskShape
  simp only [h]
  rw [map_length_ssytRows, diagramOfRowLens_rowLens]

/-- If RSK sends `w` to a pair of tableaux of shape `μ`, then `is(w) = μ_1`. -/
theorem lisLength_eq_partitionPart_of_rsk_eq {n : ℕ} {w : Equiv.Perm (Fin n)}
    {μ : n.Partition} {P Q : SemistandardYoungTableau (youngDiagramOf μ)}
    (h : rsk (permNatMatrix w) = (ssytRows P, ssytRows Q)) :
    lisLength ⇑w = partitionPart μ 0 := by
  rw [← rskShape_rowLen_zero, rskShape_eq_of_rsk_eq h, rowLen_youngDiagramOf]

/-! ### The RSK correspondence for permutations -/

/-- The pairs `(P, Q)` of standard Young tableaux of a common shape `ν ⊢ N`. -/
abbrev SYTPair (N : ℕ) : Type :=
  Σ nu : N.Partition, StandardYoungTableau (youngDiagramOf nu) ×
    StandardYoungTableau (youngDiagramOf nu)

/-- For a pair `(P, Q)` of standard Young tableaux of a common shape `ν ⊢ N`, there is a unique
`w ∈ 𝔖_N` whose RSK image is `(P, Q)`. -/
theorem existsUnique_rsk_eq {N : ℕ} (x : SYTPair N) :
    ∃! w : Equiv.Perm (Fin N), rsk (permNatMatrix w) = (ssytRows x.2.1.1, ssytRows x.2.2.1) :=
  (rsk_permNatMatrix N).2 _ x.2.1.1 x.2.2.1 (card_cells_youngDiagramOf x.1)
    x.2.1.2 x.2.2.2

/-- The inverse of the RSK correspondence `w ↦ (P, Q)` on `𝔖_N`. -/
noncomputable def rskInv {N : ℕ} (x : SYTPair N) : Equiv.Perm (Fin N) :=
  (existsUnique_rsk_eq x).exists.choose

/-- The RSK image of `rskInv (P, Q)` is `(P, Q)`. -/
theorem rsk_rskInv {N : ℕ} (x : SYTPair N) :
    rsk (permNatMatrix (rskInv x)) = (ssytRows x.2.1.1, ssytRows x.2.2.1) :=
  (existsUnique_rsk_eq x).exists.choose_spec

/-- Standard Young tableaux of shapes `ν` and `ν'` with the same rows have the same shape and
are equal. -/
theorem eq_and_heq_of_ssytRows_eq {N : ℕ} {nu nu' : N.Partition}
    {P : StandardYoungTableau (youngDiagramOf nu)} {P' : StandardYoungTableau (youngDiagramOf nu')}
    (h : ssytRows P.1 = ssytRows P'.1) :
    nu = nu' ∧ HEq P P' := by
  have e := Sigma.mk.inj_iff.mp (ssytRows_injective _ _ h)
  have hnu : nu = nu' := youngDiagramOf_injective N e.1
  subst hnu
  exact ⟨rfl, heq_of_eq (Subtype.ext (eq_of_heq e.2))⟩

/-- The map `rskInv` is injective. -/
theorem rskInv_injective {N : ℕ} : Function.Injective (rskInv (N := N)) := by
  rintro ⟨nu, P, Q⟩ ⟨nu', P', Q'⟩ h
  have h' := rsk_rskInv ⟨nu, P, Q⟩
  rw [h, rsk_rskInv] at h'
  simp only [Prod.mk.injEq] at h'
  obtain ⟨hnu, hP⟩ := eq_and_heq_of_ssytRows_eq h'.1
  subst hnu
  obtain ⟨-, hQ⟩ := eq_and_heq_of_ssytRows_eq h'.2
  rw [eq_of_heq hP, eq_of_heq hQ]

/-- The map `rskInv` is surjective. -/
theorem rskInv_surjective {N : ℕ} : Function.Surjective (rskInv (N := N)) := by
  intro w
  obtain ⟨μ, P, Q, hμ, hP, hQ, hw⟩ := (rsk_permNatMatrix N).1 w
  obtain ⟨nu, rfl⟩ := exists_youngDiagramOf_eq μ hμ
  exact ⟨⟨nu, ⟨P, hP⟩, ⟨Q, hQ⟩⟩, (existsUnique_rsk_eq _).unique (rsk_rskInv _) hw⟩

/-- The RSK correspondence between `𝔖_N` and the pairs of standard Young tableaux of a common
shape `ν ⊢ N` (Theorem 7.11.5 for permutations). -/
noncomputable def rskEquiv (N : ℕ) : SYTPair N ≃ Equiv.Perm (Fin N) :=
  Equiv.ofBijective rskInv ⟨rskInv_injective, rskInv_surjective⟩

/-- `rskEquiv N` sends `(P, Q)` to `rskInv (P, Q)`. -/
@[simp]
theorem rskEquiv_apply {N : ℕ} (x : SYTPair N) : rskEquiv N x = rskInv x :=
  rfl

/-- **Corollary 7.23.12** (p. 387). The number `g_p(n)` of permutations `w ∈ 𝔖_n` with
`is(w) = p` is `∑_{λ ⊢ n, λ_1 = p} (f^λ)²`. -/
@[enumerative_combinatorics "cor_7_23_12"]
theorem card_filter_lisLength_eq {n : ℕ} (p : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => lisLength ⇑w = p).card =
      ∑ μ ∈ univ.filter (fun μ : n.Partition => partitionPart μ 0 = p),
        numSYT (youngDiagramOf μ) ^ 2 := by
  have hfin : ∀ μ : {μ : n.Partition // partitionPart μ 0 = p},
      Finite (StandardYoungTableau (youngDiagramOf μ.1) ×
        StandardYoungTableau (youngDiagramOf μ.1)) := fun μ =>
    Finite.of_injective (fun pq => rskEquiv n ⟨μ.1, pq⟩) fun a b hab =>
      eq_of_heq (Sigma.mk.inj_iff.mp ((rskEquiv n).injective hab)).2
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card,
    ← Nat.card_congr ((rskEquiv n).subtypeEquiv (p := fun x => partitionPart x.1 0 = p)
      fun x => by rw [rskEquiv_apply, lisLength_eq_partitionPart_of_rsk_eq (rsk_rskInv x)]),
    Nat.card_congr (Equiv.subtypeSigmaEquiv (fun μ : n.Partition =>
      StandardYoungTableau (youngDiagramOf μ) × StandardYoungTableau (youngDiagramOf μ))
      fun μ => partitionPart μ 0 = p), Nat.card_sigma,
    Finset.sum_subtype (univ.filter fun μ : n.Partition => partitionPart μ 0 = p)
      (p := fun μ => partitionPart μ 0 = p) (fun μ => by simp)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Nat.card_prod, numSYT, sq]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable {n : ℕ}

/-! ### Reversal of words -/

section Reversal

variable {α : Type*} [LinearOrder α]

/-- The reversed word `w ∘ Fin.rev` is strictly increasing on `s` if and only if `w` is strictly
decreasing on the image of `s` under `Fin.rev`. -/
theorem strictMonoOn_comp_rev_iff {w : Fin n → α} {s : Finset (Fin n)} :
    StrictMonoOn (w ∘ Fin.rev) (s : Set (Fin n)) ↔
      StrictAntiOn w ((s.map Fin.revPerm.toEmbedding : Finset (Fin n)) : Set (Fin n)) := by
  constructor
  · intro h a ha b hb hab
    simp only [coe_map, Set.mem_image, mem_coe, Equiv.coe_toEmbedding, Fin.revPerm_apply] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact h hb ha (Fin.rev_lt_rev.mp hab)
  · intro h a ha b hb hab
    exact h (Finset.mem_map_of_mem _ hb) (Finset.mem_map_of_mem _ ha) (Fin.rev_lt_rev.mpr hab)

/-- The longest union of `i` increasing subsequences of the reversed word `w ∘ Fin.rev` has the
same length as the longest union of `i` decreasing subsequences of `w`. -/
theorem maxIncUnionLength_comp_rev (w : Fin n → α) (i : ℕ) :
    maxIncUnionLength (w ∘ Fin.rev) i = maxDecUnionLength w i := by
  classical
  unfold maxIncUnionLength maxDecUnionLength
  apply le_antisymm
  · refine Finset.sup_le fun s hs => ?_
    obtain ⟨f, hf, rfl⟩ := (Finset.mem_filter.mp hs).2
    have hmem : (univ.biUnion f).map Fin.revPerm.toEmbedding ∈ (univ.filter fun s =>
        ∃ f : Fin i → Finset (Fin n), (∀ j, StrictAntiOn w (f j : Set (Fin n))) ∧
          s = univ.biUnion f) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (f j).map
        Fin.revPerm.toEmbedding, fun j => strictMonoOn_comp_rev_iff.mp (hf j), ?_⟩
      ext x
      simp
    calc (univ.biUnion f).card = ((univ.biUnion f).map Fin.revPerm.toEmbedding).card :=
          (Finset.card_map _).symm
      _ ≤ _ := Finset.le_sup (f := card) hmem
  · refine Finset.sup_le fun s hs => ?_
    obtain ⟨f, hf, rfl⟩ := (Finset.mem_filter.mp hs).2
    have hmem : (univ.biUnion f).map Fin.revPerm.toEmbedding ∈ (univ.filter fun s =>
        ∃ f : Fin i → Finset (Fin n), (∀ j, StrictMonoOn (w ∘ Fin.rev) (f j : Set (Fin n))) ∧
          s = univ.biUnion f) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (f j).map
        Fin.revPerm.toEmbedding, fun j => strictMonoOn_comp_rev_iff.mpr ?_, ?_⟩
      · simpa [Finset.map_map] using hf j
      · ext x
        simp
    calc (univ.biUnion f).card = ((univ.biUnion f).map Fin.revPerm.toEmbedding).card :=
          (Finset.card_map _).symm
      _ ≤ _ := Finset.le_sup (f := card) hmem

/-- The reversed word `w ∘ Fin.rev` has an increasing subsequence of length `k` if and only if
`w` has a decreasing subsequence of length `k`. -/
theorem hasIncreasingSubseq_comp_rev_iff (w : Fin n → α) (k : ℕ) :
    HasIncreasingSubseq (w ∘ Fin.rev) k ↔ HasDecreasingSubseq w k := by
  constructor
  · rintro ⟨f, hf, hw⟩
    exact ⟨fun a => Fin.rev (f (Fin.rev a)),
      fun a b hab => Fin.rev_lt_rev.mpr (hf _ _ (Fin.rev_lt_rev.mpr hab)),
      fun a b hab => hw _ _ (Fin.rev_lt_rev.mpr hab)⟩
  · rintro ⟨f, hf, hw⟩
    refine ⟨fun a => Fin.rev (f (Fin.rev a)),
      fun a b hab => Fin.rev_lt_rev.mpr (hf _ _ (Fin.rev_lt_rev.mpr hab)), fun a b hab => ?_⟩
    simpa using hw _ _ (Fin.rev_lt_rev.mpr hab)

/-- The longest increasing subsequence of the reversed word `w ∘ Fin.rev` has length
`ldsLength w`. -/
theorem lisLength_comp_rev (w : Fin n → α) : lisLength (w ∘ Fin.rev) = ldsLength w := by
  unfold lisLength ldsLength
  congr 1
  ext k
  exact hasIncreasingSubseq_comp_rev_iff w k

end Reversal

/-- As a word, `w * Fin.revPerm` is the reversal `w ∘ Fin.rev` of `w`. -/
theorem coe_mul_revPerm (w : Equiv.Perm (Fin n)) :
    ⇑(w * Fin.revPerm : Equiv.Perm (Fin n)) = ⇑w ∘ Fin.rev := by
  ext a
  simp

/-- Theorem 7.23.17 (p. 389): for `w ∈ 𝔖_n` with `sh(w) = λ` and every `i ≥ 1`,
`λ'_1 + ⋯ + λ'_i` is the length of the longest subsequence of `w` that is a union of `i`
decreasing subsequences. -/
@[enumerative_combinatorics "thm_7_23_17a"]
theorem sum_colLen_rskShape_eq_maxDecUnionLength (w : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : 1 ≤ i) :
    ∑ r ∈ range i, (rskShape w).colLen r = maxDecUnionLength (⇑w) i := by
  rw [rskShape_eq_transpose_rskShape_mul_revPerm]
  simp only [YoungDiagram.colLen_transpose]
  rw [sum_rowLen_rskShape_eq_maxIncUnionLength _ i hi, coe_mul_revPerm,
    maxIncUnionLength_comp_rev]

/-- Theorem 7.23.17, "in particular" (p. 389): for `w ∈ 𝔖_n` with `sh(w) = λ`, `λ'_1` is the
length `ds(w)` of the longest decreasing subsequence of `w`. -/
@[enumerative_combinatorics "thm_7_23_17b"]
theorem colLen_zero_rskShape_eq_ldsLength (w : Equiv.Perm (Fin n)) :
    (rskShape w).colLen 0 = ldsLength (⇑w) := by
  rw [rskShape_eq_transpose_rskShape_mul_revPerm, YoungDiagram.colLen_transpose,
    rskShape_rowLen_zero, coe_mul_revPerm, lisLength_comp_rev]

/-! ### Shapes of RSK tableaux -/

/-- The length of column `i` of the Young diagram of `μ` is the `(i + 1)`-st largest part of the
conjugate partition of `μ`. -/
theorem colLen_youngDiagramOf (μ : n.Partition) (i : ℕ) :
    (youngDiagramOf μ).colLen i = partitionPart (partitionConjugate μ) i := by
  rw [← rowLen_youngDiagramOf, youngDiagramOf_partitionConjugate, YoungDiagram.rowLen_transpose]

/-! ### The RSK bijection restricted to a shape -/

/-- The standard Young tableaux of a shape form a finite type. -/
noncomputable instance instFintypeStandardYoungTableau (lam : YoungDiagram) :
    Fintype (StandardYoungTableau lam) :=
  Fintype.ofEquiv _ (skewStandardEquivOfBot lam)

/-- The RSK shape of `w ∈ 𝔖_n` has `n` cells, and RSK sends the permutation matrix of `w` to a
pair of standard Young tableaux of that shape. -/
theorem exists_rsk_permNatMatrix_eq_rskShape (w : Equiv.Perm (Fin n)) :
    (rskShape w).cells.card = n ∧ ∃ P Q : StandardYoungTableau (rskShape w),
      rsk (permNatMatrix w) = (ssytRows P.1, ssytRows Q.1) := by
  obtain ⟨μ, P, Q, hcard, hP, hQ, h⟩ := (rsk_permNatMatrix n).1 w
  rw [rskShape_eq_of_rsk_eq h]
  exact ⟨hcard, ⟨P, hP⟩, ⟨Q, hQ⟩, h⟩

/-- Two semistandard Young tableaux of the same shape with the same rows are equal. -/
theorem eq_of_ssytRows_eq {μ : YoungDiagram} {T T' : SemistandardYoungTableau μ}
    (h : ssytRows T = ssytRows T') : T = T' :=
  eq_of_heq (Sigma.mk.inj_iff.mp (ssytRows_injective T T' h)).2

open scoped Classical in
/-- RSK, restricted to the permutations of shape `λ`, is a bijection onto the pairs of standard
Young tableaux of shape `λ` that carries `(D(w⁻¹), D(w))` to `(D(P), D(Q))`. -/
theorem sum_filter_rskShape_eq_sum_sytDescentSet {M : Type*} [AddCommMonoid M]
    (lam : YoungDiagram) (hlam : lam.cells.card = n) (G : Finset ℕ → Finset ℕ → M) :
    ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => rskShape w = lam),
        G (invDescentSet w) (descentSet ⇑w) =
      ∑ PQ : StandardYoungTableau lam × StandardYoungTableau lam,
        G (sytDescentSet PQ.1) (sytDescentSet PQ.2) := by
  have hex : ∀ PQ : StandardYoungTableau lam × StandardYoungTableau lam,
      ∃! w : Equiv.Perm (Fin n), rsk (permNatMatrix w) = (ssytRows PQ.1.1, ssytRows PQ.2.1) :=
    fun PQ => (rsk_permNatMatrix n).2 lam PQ.1.1 PQ.2.1 hlam PQ.1.2 PQ.2.2
  choose i hi hiu using hex
  symm
  refine Finset.sum_bij (fun PQ _ => i PQ)
    (fun PQ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rskShape_eq_of_rsk_eq (hi PQ)⟩)
    (fun PQ _ PQ' _ h => ?_) (fun w hw => ?_) (fun PQ _ => ?_)
  · have h1 := hi PQ
    rw [h, hi PQ'] at h1
    obtain ⟨h1, h2⟩ := Prod.mk.inj h1
    exact Prod.ext (Subtype.ext (eq_of_ssytRows_eq h1.symm))
      (Subtype.ext (eq_of_ssytRows_eq h2.symm))
  · obtain rfl : rskShape w = lam := (Finset.mem_filter.mp hw).2
    obtain ⟨-, P, Q, h⟩ := exists_rsk_permNatMatrix_eq_rskShape w
    exact ⟨(P, Q), Finset.mem_univ _, (hiu (P, Q) w h).symm⟩
  · rw [sytDescentSet_insertion_eq_invDescentSet (i PQ) PQ.1 PQ.2 (hi PQ),
      sytDescentSet_recording_eq_descentSet (i PQ) PQ.1 PQ.2 (hi PQ)]

/-- Summing over the permutations whose shape satisfies `Φ` is summing over the pairs of
standard Young tableaux of the same shape `λ ⊢ n` with `Φ λ`. -/
theorem sum_filter_rskShape_eq_sum_partition {M : Type*} [AddCommMonoid M]
    (Φ : YoungDiagram → Prop) [DecidablePred Φ] (G : Finset ℕ → Finset ℕ → M) :
    ∑ w ∈ univ.filter (fun w : Equiv.Perm (Fin n) => Φ (rskShape w)),
        G (invDescentSet w) (descentSet ⇑w) =
      ∑ μ ∈ univ.filter (fun μ : n.Partition => Φ (youngDiagramOf μ)),
        ∑ PQ : StandardYoungTableau (youngDiagramOf μ) × StandardYoungTableau (youngDiagramOf μ),
          G (sytDescentSet PQ.1) (sytDescentSet PQ.2) := by
  classical
  have hbij := bijOn_youngDiagramOf n
  rw [Finset.sum_congr rfl fun μ _ =>
    (sum_filter_rskShape_eq_sum_sytDescentSet (youngDiagramOf μ)
      (hbij.mapsTo (Set.mem_univ μ)) G).symm, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    refine ⟨fun hw => ?_, fun ⟨μ, hμ, hw⟩ => hw ▸ hμ⟩
    obtain ⟨μ, -, hμ⟩ := hbij.surjOn (exists_rsk_permNatMatrix_eq_rskShape w).1
    exact ⟨μ, hμ ▸ hw, hμ.symm⟩
  · intro μ _ μ' _ hne
    exact Finset.disjoint_left.mpr fun w hw hw' => hne <|
      hbij.injOn (Set.mem_univ _) (Set.mem_univ _)
        ((Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hw').2)

/-! ### Corollary 7.23.18 -/

/-- `is(w) = p` and `ds(w) = q` if and only if the RSK shape of `w` has first row length `p` and
first column length `q`. -/
theorem lisLength_ldsLength_eq_iff (w : Equiv.Perm (Fin n)) (p q : ℕ) :
    (lisLength (⇑w) = p ∧ ldsLength (⇑w) = q) ↔
      ((rskShape w).rowLen 0 = p ∧ (rskShape w).colLen 0 = q) := by
  rw [rskShape_rowLen_zero, colLen_zero_rskShape_eq_ldsLength]

/-- `μ_1 = p` and `μ'_1 = q` if and only if the Young diagram of `μ` has first row length `p` and
first column length `q`. -/
theorem partitionPart_eq_iff (μ : n.Partition) (p q : ℕ) :
    (partitionPart μ 0 = p ∧ partitionPart (partitionConjugate μ) 0 = q) ↔
      ((youngDiagramOf μ).rowLen 0 = p ∧ (youngDiagramOf μ).colLen 0 = q) := by
  rw [rowLen_youngDiagramOf, colLen_youngDiagramOf]

/-- Corollary 7.23.18 (p. 389): the number `g_{p,q}(n)` of `w ∈ 𝔖_n` with `is(w) = p` and
`ds(w) = q` is `∑ (f^λ)²` over the partitions `λ ⊢ n` with `λ_1 = p` and `λ'_1 = q`. -/
@[enumerative_combinatorics "cor_7_23_18"]
theorem card_lisLength_ldsLength_eq_sum_numSYT_sq (p q : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => lisLength (⇑w) = p ∧ ldsLength (⇑w) = q).card =
      ∑ μ ∈ univ.filter (fun μ : n.Partition =>
          partitionPart μ 0 = p ∧ partitionPart (partitionConjugate μ) 0 = q),
        numSYT (youngDiagramOf μ) ^ 2 := by
  rw [Finset.filter_congr fun w _ => lisLength_ldsLength_eq_iff w p q,
    Finset.filter_congr fun μ _ => partitionPart_eq_iff μ p q, Finset.card_eq_sum_ones,
    sum_filter_rskShape_eq_sum_partition (fun lam => lam.rowLen 0 = p ∧ lam.colLen 0 = q)
      (fun _ _ => (1 : ℕ))]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, numSYT,
    Nat.card_eq_fintype_card, sq]

/-! ### Proposition 7.23.20 -/

/-- Proposition 7.23.20 (p. 390): for fixed `p`, `q`, `n`, with `g_{p,q,S,T}(n)` the number of
`w ∈ 𝔖_n` with `is(w) = p`, `ds(w) = q`, `D(w⁻¹) = S` and `D(w) = T`,
`∑_{S,T ⊆ [n-1]} g_{p,q,S,T}(n) L_{co(S)}(x) L_{co(T)}(y) = ∑ s_λ(x) s_λ(y)`, the sum over the
partitions `λ ⊢ n` with `λ_1 = p` and `λ'_1 = q`. -/
@[enumerative_combinatorics "prop_7_23_20"]
theorem sum_card_descentSet_fundamentalQSym_eq_sum_schurFun (R : Type*) [CommRing R]
    (p q : ℕ) :
    ∑ S ∈ (Icc 1 (n - 1)).powerset, ∑ T ∈ (Icc 1 (n - 1)).powerset,
        (((univ.filter fun w : Equiv.Perm (Fin n) => lisLength (⇑w) = p ∧
            ldsLength (⇑w) = q ∧ invDescentSet w = S ∧ descentSet (⇑w) = T).card : ℕ) :
          MvPowerSeries (ℕ ⊕ ℕ) R) *
          (xVars R (fundamentalQSym R (compOfSet n S)) *
            yVars R (fundamentalQSym R (compOfSet n T))) =
      ∑ μ ∈ univ.filter (fun μ : n.Partition =>
          partitionPart μ 0 = p ∧ partitionPart (partitionConjugate μ) 0 = q),
        xVars R (schurFun R (youngDiagramOf μ)) * yVars R (schurFun R (youngDiagramOf μ)) := by
  set G : Finset ℕ → Finset ℕ → MvPowerSeries (ℕ ⊕ ℕ) R := fun S T =>
    xVars R (fundamentalQSym R (compOfSet n S)) * yVars R (fundamentalQSym R (compOfSet n T))
  set s := univ.filter fun w : Equiv.Perm (Fin n) => lisLength (⇑w) = p ∧ ldsLength (⇑w) = q
    with hs
  have hL : ∑ S ∈ (Icc 1 (n - 1)).powerset, ∑ T ∈ (Icc 1 (n - 1)).powerset,
        (((univ.filter fun w : Equiv.Perm (Fin n) => lisLength (⇑w) = p ∧
            ldsLength (⇑w) = q ∧ invDescentSet w = S ∧ descentSet (⇑w) = T).card : ℕ) :
          MvPowerSeries (ℕ ⊕ ℕ) R) * G S T =
      ∑ w ∈ s, G (invDescentSet w) (descentSet ⇑w) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s)
      (t := (Icc 1 (n - 1)).powerset ×ˢ (Icc 1 (n - 1)).powerset)
      (g := fun w => (invDescentSet w, descentSet ⇑w))
      (fun w _ => Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
        (descentSet_subset_Icc _), Finset.mem_powerset.mpr
        (descentSet_subset_Icc _)⟩), Finset.sum_product]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_congr rfl fun w hw => by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Finset.mem_filter.mp hw).2
        rw [h₁, h₂],
      Finset.sum_const, nsmul_eq_mul, hs, Finset.filter_filter]
    congr 3
    ext w
    simp [and_assoc]
  rw [hL, hs, Finset.filter_congr fun w _ => lisLength_ldsLength_eq_iff w p q,
    Finset.filter_congr fun μ _ => partitionPart_eq_iff μ p q,
    sum_filter_rskShape_eq_sum_partition (fun lam => lam.rowLen 0 = p ∧ lam.colLen 0 = q)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hcard := (bijOn_youngDiagramOf n).mapsTo (Set.mem_univ μ)
  rw [schurFun_eq_sum_fundamentalQSym_sytDescentSet R _ hcard,
    Fintype.sum_equiv (skewStandardEquivOfBot _) _
      (fun T => fundamentalQSym R (compOfSet n (sytDescentSet T))) fun _ => rfl,
    map_sum, map_sum, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]

end EnumerativeCombinatorics
