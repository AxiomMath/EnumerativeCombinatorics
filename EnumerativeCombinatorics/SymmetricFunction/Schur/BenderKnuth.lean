/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Skew Schur functions are symmetric (Theorem 7.10.2)

The Bender–Knuth involution (Stanley, *Enumerative Combinatorics* Vol. 2, proof of
Theorem 7.10.2, p. 311). Fix an entry value `i`. In a semistandard tableau `T` of skew shape
`λ/μ`, a cell holding `i` with `i + 1` directly below it, or holding `i + 1` with `i` directly
above it, is *paired*; the other cells holding `i` or `i + 1` are *free*. In each row the free
cells form an interval of columns, holding `i^a (i+1)^b` from left to right. Replacing the
entries of that interval, read backwards, by their images under the transposition `(i i+1)`
turns it into `i^b (i+1)^a`. This gives a semistandard tableau of the same shape whose type is
that of `T` with `i` and `i + 1` exchanged, and doing it twice gives back `T`.

Hence `K_{λ/μ, α}` is invariant under exchanging `α i` and `α (i + 1)`, so `s_{λ/μ}` is invariant
under every exchange of `x_i` and `x_{i+1}`; it is homogeneous of degree `|λ/μ|` because every
tableau of shape `λ/μ` has `|λ/μ|` entries.

## Main definitions

* `SkewSemistandardYoungTableau.BenderKnuthFree`: the free cells for the value `i`.
* `SkewSemistandardYoungTableau.benderKnuth`: the Bender–Knuth involution.

## Main results

* `SkewSemistandardYoungTableau.benderKnuth_benderKnuth`: `benderKnuth` is an involution.
* `SkewSemistandardYoungTableau.content_benderKnuth`: `benderKnuth` exchanges the multiplicities of
  `i` and `i + 1`.
* `skewKostka_eq_of_swap`: `K_{λ/μ, α}` is invariant under exchanging `α i` and `α (i + 1)`.
* `skewSchurFun_mem_symmetricFunctionsDeg_aux`: `s_{λ/μ} ∈ Λ^{|λ/μ|}_R`.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open MvPowerSeries

namespace SkewSemistandardYoungTableau

variable {lam μ : YoungDiagram} (T : SkewSemistandardYoungTableau lam μ)

/-- The entries of a row of `λ/μ` weakly increase from left to right. -/
theorem entry_le_of_le {r j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) (h₂ : (r, j₂) ∈ lam) (h₁ : (r, j₁) ∉ μ) :
    T r j₁ ≤ T r j₂ := by
  rcases hj.lt_or_eq with hj | rfl
  · exact T.row_weak' hj h₂ h₁
  · exact le_rfl

/-- The entries of a column of `λ/μ` strictly increase from top to bottom. -/
theorem entry_lt_of_lt {r₁ r₂ j : ℕ} (hr : r₁ < r₂) (h₂ : (r₂, j) ∈ lam) (h₁ : (r₁, j) ∉ μ) :
    T r₁ j < T r₂ j :=
  T.col_strict' hr h₂ h₁

/-- The entry at a cell outside `λ/μ` is `0`. -/
theorem entry_eq_zero {r c : ℕ} (h : (r, c) ∉ lam ∨ (r, c) ∈ μ) : T r c = 0 :=
  T.zeros' h

/-- If `(r, c)` is not in a Young diagram, then neither is any cell weakly below and to the
right of it. -/
theorem notMem_of_notMem {ν : YoungDiagram} {r c r' c' : ℕ} (h : (r, c) ∉ ν) (hr : r ≤ r')
    (hc : c ≤ c') : (r', c') ∉ ν :=
  fun h' => h (ν.up_left_mem hr hc h')


variable (i : ℕ)

/-- The cell `(r, c)` of `λ/μ` holds `i` and the cell below it holds `i + 1`. -/
def BenderKnuthPairedDown (r c : ℕ) : Prop :=
  (r, c) ∉ μ ∧ T r c = i ∧ (r + 1, c) ∈ lam ∧ T (r + 1) c = i + 1

/-- The cell `(r, c)` is paired: it holds `i` with `i + 1` below, or `i + 1` with `i` above. -/
def BenderKnuthPaired (r c : ℕ) : Prop :=
  BenderKnuthPairedDown T i r c ∨ ∃ r', r = r' + 1 ∧ BenderKnuthPairedDown T i r' c

/-- The cell `(r, c)` of `λ/μ` is free: it holds `i` or `i + 1` and is not paired. -/
def BenderKnuthFree (r c : ℕ) : Prop :=
  (r, c) ∈ lam ∧ (r, c) ∉ μ ∧ (T r c = i ∨ T r c = i + 1) ∧ ¬ BenderKnuthPaired T i r c

variable {T i}

/-- A cell holding `i` with `i + 1` below it is paired. -/
theorem BenderKnuthPairedDown.benderKnuthPaired {r c : ℕ} (h : BenderKnuthPairedDown T i r c) :
    BenderKnuthPaired T i r c := Or.inl h

/-- The cell below a cell holding `i` with `i + 1` below it is paired. -/
theorem BenderKnuthPairedDown.benderKnuthPaired_succ {r c : ℕ} (h : BenderKnuthPairedDown T i r c) :
    BenderKnuthPaired T i (r + 1) c :=
  Or.inr ⟨r, rfl, h⟩

/-- A cell holding `i` with `i + 1` below it is not free. -/
theorem BenderKnuthPairedDown.not_benderKnuthFree {r c : ℕ} (h : BenderKnuthPairedDown T i r c) :
    ¬ BenderKnuthFree T i r c :=
  fun hf => hf.2.2.2 h.benderKnuthPaired

/-- The cell below a cell holding `i` with `i + 1` below it is not free. -/
theorem BenderKnuthPairedDown.not_benderKnuthFree_succ {r c : ℕ}
    (h : BenderKnuthPairedDown T i r c) :
    ¬ BenderKnuthFree T i (r + 1) c :=
  fun hf => hf.2.2.2 h.benderKnuthPaired_succ

/-- A cell holding `i` to the left of a paired `i` in the same row is paired. -/
theorem BenderKnuthPairedDown.of_le {r c c' : ℕ} (h : BenderKnuthPairedDown T i r c) (hc : c' ≤ c)
    (hm : (r, c') ∉ μ) (hv : T r c' = i) : BenderKnuthPairedDown T i r c' := by
  obtain ⟨-, -, hl, hv'⟩ := h
  have hl' : (r + 1, c') ∈ lam := lam.up_left_mem le_rfl hc hl
  have h1 := T.entry_le_of_le hc hl (notMem_of_notMem hm (Nat.le_add_right r 1) le_rfl)
  have h2 := T.entry_lt_of_lt (Nat.lt_add_one r) hl' hm
  exact ⟨hm, hv, hl', by omega⟩

/-- A cell holding `i + 1` to the right of a paired `i + 1` in the same row is paired. -/
theorem BenderKnuthPairedDown.of_ge {r c c' : ℕ} (h : BenderKnuthPairedDown T i r c) (hc : c ≤ c')
    (hl : (r + 1, c') ∈ lam) (hv : T (r + 1) c' = i + 1) : BenderKnuthPairedDown T i r c' := by
  obtain ⟨hm, hv₀, -, -⟩ := h
  have hm' : (r, c') ∉ μ := notMem_of_notMem hm le_rfl hc
  have h1 := T.entry_le_of_le hc (lam.up_left_mem (Nat.le_add_right r 1) le_rfl hl) hm
  have h2 := T.entry_lt_of_lt (Nat.lt_add_one r) hl hm'
  exact ⟨hm', by omega, hl, hv⟩

/-- An `i` above an `i + 1` in the same column of `λ/μ` sits directly above it, and is paired. -/
theorem benderKnuthPairedDown_of_lt {r₁ r₂ c : ℕ} (hr : r₁ < r₂) (hl : (r₂, c) ∈ lam)
    (hm : (r₁, c) ∉ μ) (h₁ : T r₁ c = i) (h₂ : T r₂ c = i + 1) :
    r₂ = r₁ + 1 ∧ BenderKnuthPairedDown T i r₁ c := by
  obtain rfl : r₂ = r₁ + 1 := by
    by_contra hne
    have hl' : (r₁ + 1, c) ∈ lam := lam.up_left_mem (by omega) le_rfl hl
    have a := T.entry_lt_of_lt (Nat.lt_add_one r₁) hl' hm
    have b := T.entry_lt_of_lt (show r₁ + 1 < r₂ by omega) hl
      (notMem_of_notMem hm (Nat.le_add_right r₁ 1) le_rfl)
    omega
  exact ⟨rfl, hm, h₁, hl, h₂⟩

/-- A free cell lies in `λ`. -/
theorem BenderKnuthFree.mem {r c : ℕ} (h : BenderKnuthFree T i r c) : (r, c) ∈ lam := h.1

/-- A free cell does not lie in `μ`. -/
theorem BenderKnuthFree.notMem {r c : ℕ} (h : BenderKnuthFree T i r c) : (r, c) ∉ μ := h.2.1

/-- A free cell holds `i` or `i + 1`. -/
theorem BenderKnuthFree.entry {r c : ℕ} (h : BenderKnuthFree T i r c) :
    T r c = i ∨ T r c = i + 1 := h.2.2.1

/-- A cell of `λ/μ` holding `i` that is not free is paired downwards. -/
theorem benderKnuthPairedDown_of_not_benderKnuthFree {r c : ℕ} (hl : (r, c) ∈ lam) (hm : (r, c) ∉ μ)
    (hv : T r c = i) (hf : ¬ BenderKnuthFree T i r c) : BenderKnuthPairedDown T i r c := by
  have hp : BenderKnuthPaired T i r c := not_not.1 fun hp => hf ⟨hl, hm, Or.inl hv, hp⟩
  rcases hp with hp | ⟨r', rfl, hp⟩
  · exact hp
  · have := hp.2.2.2
    omega

/-- A cell holding `i + 1` that is not free is paired upwards. -/
theorem benderKnuthPairedDown_pred_of_not_benderKnuthFree {r c : ℕ} (hl : (r, c) ∈ lam)
    (hm : (r, c) ∉ μ) (hv : T r c = i + 1) (hf : ¬ BenderKnuthFree T i r c) :
    ∃ r', r = r' + 1 ∧ BenderKnuthPairedDown T i r' c := by
  have hp : BenderKnuthPaired T i r c := not_not.1 fun hp => hf ⟨hl, hm, Or.inr hv, hp⟩
  rcases hp with hp | hp
  · have := hp.2.1
    omega
  · exact hp

/-- Two free cells never lie in the same column. -/
theorem BenderKnuthFree.eq_of_col {r₁ r₂ c : ℕ} (h₁ : BenderKnuthFree T i r₁ c)
    (h₂ : BenderKnuthFree T i r₂ c) :
    r₁ = r₂ := by
  have key : ∀ {a b : ℕ}, BenderKnuthFree T i a c → BenderKnuthFree T i b c → ¬ a < b := by
    intro a b ha hb hab
    have hlt := T.entry_lt_of_lt hab hb.mem ha.notMem
    obtain ⟨hva, hvb⟩ : T a c = i ∧ T b c = i + 1 := by
      rcases ha.entry with h | h <;> rcases hb.entry with h' | h' <;> omega
    exact (benderKnuthPairedDown_of_lt hab hb.mem ha.notMem hva hvb).2.not_benderKnuthFree ha
  exact le_antisymm (not_lt.1 (key h₂ h₁)) (not_lt.1 (key h₁ h₂))

/-- The free cells of a row form an interval of columns. -/
theorem BenderKnuthFree.of_le_of_le {r c₁ c₂ c : ℕ} (h₁ : BenderKnuthFree T i r c₁)
    (h₂ : BenderKnuthFree T i r c₂) (hc₁ : c₁ ≤ c) (hc₂ : c ≤ c₂) : BenderKnuthFree T i r c := by
  have hl : (r, c) ∈ lam := lam.up_left_mem le_rfl hc₂ h₂.mem
  have hm : (r, c) ∉ μ := notMem_of_notMem h₁.notMem le_rfl hc₁
  have a := T.entry_le_of_le hc₁ hl h₁.notMem
  have b := T.entry_le_of_le hc₂ h₂.mem hm
  have hv₁ := h₁.entry
  have hv₂ := h₂.entry
  refine ⟨hl, hm, by omega, ?_⟩
  rintro (hp | ⟨r', rfl, hp⟩)
  · exact (hp.of_le hc₁ h₁.notMem (by have := hp.2.1; omega)).not_benderKnuthFree h₁
  · exact (hp.of_ge hc₂ h₂.mem (by have := hp.2.2.2; omega)).not_benderKnuthFree_succ h₂

/-- The set of free columns of a row is bounded above. -/
theorem bddAbove_benderKnuthFree (r : ℕ) : BddAbove {c | BenderKnuthFree T i r c} :=
  ⟨lam.rowLen r, fun _ hc => (YoungDiagram.mem_iff_lt_rowLen.1 hc.mem).le⟩

variable (T i)

/-- The leftmost free column of row `r`. -/
noncomputable def benderKnuthLeft (r : ℕ) : ℕ := sInf {c | BenderKnuthFree T i r c}

/-- The rightmost free column of row `r`. -/
noncomputable def benderKnuthRight (r : ℕ) : ℕ := sSup {c | BenderKnuthFree T i r c}

/-- The reflection of the interval of free columns of row `r`. -/
noncomputable def benderKnuthMirror (r c : ℕ) : ℕ :=
  benderKnuthLeft T i r + benderKnuthRight T i r - c

variable {T i}

/-- A free column of row `r` is at least the leftmost free column `benderKnuthLeft T i r`. -/
theorem BenderKnuthFree.benderKnuthLeft_le {r c : ℕ} (h : BenderKnuthFree T i r c) :
    benderKnuthLeft T i r ≤ c := Nat.sInf_le h

/-- A free column of row `r` is at most the rightmost free column `benderKnuthRight T i r`. -/
theorem BenderKnuthFree.le_benderKnuthRight {r c : ℕ} (h : BenderKnuthFree T i r c) :
    c ≤ benderKnuthRight T i r :=
  le_csSup (bddAbove_benderKnuthFree r) h

/-- If row `r` has a free cell, then its leftmost free column is free. -/
theorem BenderKnuthFree.benderKnuthFree_benderKnuthLeft {r c : ℕ} (h : BenderKnuthFree T i r c) :
    BenderKnuthFree T i r (benderKnuthLeft T i r) :=
  Nat.sInf_mem (s := {c | BenderKnuthFree T i r c}) ⟨c, h⟩

/-- If row `r` has a free cell, then its rightmost free column is free. -/
theorem BenderKnuthFree.benderKnuthFree_benderKnuthRight {r c : ℕ} (h : BenderKnuthFree T i r c) :
    BenderKnuthFree T i r (benderKnuthRight T i r) :=
  Nat.sSup_mem (s := {c | BenderKnuthFree T i r c}) ⟨c, h⟩ (bddAbove_benderKnuthFree r)

/-- The mirror image of a free cell in its row is free. -/
theorem BenderKnuthFree.benderKnuthFree_benderKnuthMirror {r c : ℕ} (h : BenderKnuthFree T i r c) :
    BenderKnuthFree T i r (benderKnuthMirror T i r c) := by
  have := h.benderKnuthLeft_le
  have := h.le_benderKnuthRight
  exact h.benderKnuthFree_benderKnuthLeft.of_le_of_le h.benderKnuthFree_benderKnuthRight
      (by unfold benderKnuthMirror; omega) (by unfold benderKnuthMirror; omega)

/-- Reflecting a free column twice gives it back. -/
theorem BenderKnuthFree.benderKnuthMirror_benderKnuthMirror {r c : ℕ}
    (h : BenderKnuthFree T i r c) :
    benderKnuthMirror T i r (benderKnuthMirror T i r c) = c := by
  have := h.benderKnuthLeft_le
  have := h.le_benderKnuthRight
  unfold benderKnuthMirror
  omega

/-- The reflection of the free columns of a row reverses their order. -/
theorem BenderKnuthFree.benderKnuthMirror_lt_benderKnuthMirror {r c₁ c₂ : ℕ}
    (h₁ : BenderKnuthFree T i r c₁) (h₂ : BenderKnuthFree T i r c₂)
    (hc : c₁ < c₂) : benderKnuthMirror T i r c₂ < benderKnuthMirror T i r c₁ := by
  have := h₁.benderKnuthLeft_le
  have := h₂.le_benderKnuthRight
  unfold benderKnuthMirror
  omega

variable (T i)

open scoped Classical in
/-- The entries of the Bender–Knuth image of `T`: on the free cells of each row, the entries
read backwards with `i` and `i + 1` exchanged; elsewhere the entries of `T`. -/
noncomputable def benderKnuthEntry (r c : ℕ) : ℕ :=
  if BenderKnuthFree T i r c then Equiv.swap i (i + 1) (T r (benderKnuthMirror T i r c)) else T r c

variable {T i}

/-- At a free cell, `benderKnuthEntry` is the entry of the mirror cell with `i` and `i + 1`
exchanged. -/
theorem benderKnuthEntry_of_benderKnuthFree {r c : ℕ} (h : BenderKnuthFree T i r c) :
    benderKnuthEntry T i r c = Equiv.swap i (i + 1) (T r (benderKnuthMirror T i r c)) := by
  rw [benderKnuthEntry, if_pos h]

/-- At a cell that is not free, `benderKnuthEntry` is the entry of `T`. -/
theorem benderKnuthEntry_of_not_benderKnuthFree {r c : ℕ} (h : ¬ BenderKnuthFree T i r c) :
    benderKnuthEntry T i r c = T r c := by
  rw [benderKnuthEntry, if_neg h]

/-- The transposition `(i i+1)` sends `i` to `i + 1` and `i + 1` to `i`. -/
theorem swap_eq_of_eq_or {x : ℕ} (hx : x = i ∨ x = i + 1) :
    (x = i ∧ Equiv.swap i (i + 1) x = i + 1) ∨ (x = i + 1 ∧ Equiv.swap i (i + 1) x = i) := by
  rcases hx with rfl | rfl
  · exact Or.inl ⟨rfl, Equiv.swap_apply_left _ _⟩
  · exact Or.inr ⟨rfl, Equiv.swap_apply_right _ _⟩

/-- At a free cell, `benderKnuthEntry` is `i` or `i + 1`. -/
theorem benderKnuthEntry_eq_or_of_benderKnuthFree {r c : ℕ} (h : BenderKnuthFree T i r c) :
    benderKnuthEntry T i r c = i ∨ benderKnuthEntry T i r c = i + 1 := by
  rw [benderKnuthEntry_of_benderKnuthFree h]
  rcases swap_eq_of_eq_or h.benderKnuthFree_benderKnuthMirror.entry with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
    simp [h']

/-- The rows of `benderKnuthEntry` weakly increase from left to right. -/
theorem benderKnuthEntry_row_weak {r j₁ j₂ : ℕ} (hj : j₁ < j₂) (h₂ : (r, j₂) ∈ lam)
    (h₁ : (r, j₁) ∉ μ) :
    benderKnuthEntry T i r j₁ ≤ benderKnuthEntry T i r j₂ := by
  have hl₁ : (r, j₁) ∈ lam := lam.up_left_mem le_rfl hj.le h₂
  have hm₂ : (r, j₂) ∉ μ := notMem_of_notMem h₁ le_rfl hj.le
  have hT := T.entry_le_of_le hj.le h₂ h₁
  by_cases f₁ : BenderKnuthFree T i r j₁ <;> by_cases f₂ : BenderKnuthFree T i r j₂
  · rw [benderKnuthEntry_of_benderKnuthFree f₁, benderKnuthEntry_of_benderKnuthFree f₂]
    have hlt := f₁.benderKnuthMirror_lt_benderKnuthMirror f₂ hj
    have hle := T.entry_le_of_le hlt.le f₁.benderKnuthFree_benderKnuthMirror.mem
        f₂.benderKnuthFree_benderKnuthMirror.notMem
    rcases swap_eq_of_eq_or f₁.benderKnuthFree_benderKnuthMirror.entry with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases swap_eq_of_eq_or f₂.benderKnuthFree_benderKnuthMirror.entry with ⟨c, d⟩ | ⟨c, d⟩ <;>
        omega
  · rw [benderKnuthEntry_of_not_benderKnuthFree f₂]
    have hb := benderKnuthEntry_eq_or_of_benderKnuthFree f₁
    have hv₁ := f₁.entry
    have : T r j₂ ≠ i := by
      intro hv
      have hp := benderKnuthPairedDown_of_not_benderKnuthFree h₂ hm₂ hv f₂
      exact (hp.of_le hj.le h₁ (by omega)).not_benderKnuthFree f₁
    omega
  · rw [benderKnuthEntry_of_not_benderKnuthFree f₁]
    have hb := benderKnuthEntry_eq_or_of_benderKnuthFree f₂
    have hv₂ := f₂.entry
    have : T r j₁ ≠ i + 1 := by
      intro hv
      obtain ⟨r', rfl, hp⟩ := benderKnuthPairedDown_pred_of_not_benderKnuthFree hl₁ h₁ hv f₁
      exact (hp.of_ge hj.le h₂ (by omega)).not_benderKnuthFree_succ f₂
    omega
  · rwa [benderKnuthEntry_of_not_benderKnuthFree f₁, benderKnuthEntry_of_not_benderKnuthFree f₂]

/-- The columns of `benderKnuthEntry` strictly increase from top to bottom. -/
theorem benderKnuthEntry_col_strict {r₁ r₂ j : ℕ} (hr : r₁ < r₂) (h₂ : (r₂, j) ∈ lam)
    (h₁ : (r₁, j) ∉ μ) : benderKnuthEntry T i r₁ j < benderKnuthEntry T i r₂ j := by
  have hT := T.entry_lt_of_lt hr h₂ h₁
  by_cases hp : T r₁ j = i ∧ T r₂ j = i + 1
  · obtain ⟨rfl, hpd⟩ := benderKnuthPairedDown_of_lt hr h₂ h₁ hp.1 hp.2
    rwa [benderKnuthEntry_of_not_benderKnuthFree hpd.not_benderKnuthFree,
        benderKnuthEntry_of_not_benderKnuthFree hpd.not_benderKnuthFree_succ]
  by_cases f₁ : BenderKnuthFree T i r₁ j
  · have f₂ : ¬ BenderKnuthFree T i r₂ j := fun f₂ => by have := f₁.eq_of_col f₂; omega
    rw [benderKnuthEntry_of_not_benderKnuthFree f₂]
    have hb := benderKnuthEntry_eq_or_of_benderKnuthFree f₁
    have hv₁ := f₁.entry
    omega
  · rw [benderKnuthEntry_of_not_benderKnuthFree f₁]
    by_cases f₂ : BenderKnuthFree T i r₂ j
    · have hb := benderKnuthEntry_eq_or_of_benderKnuthFree f₂
      have hv₂ := f₂.entry
      omega
    · rwa [benderKnuthEntry_of_not_benderKnuthFree f₂]

/-- `benderKnuthEntry` vanishes outside `λ/μ`. -/
theorem benderKnuthEntry_eq_zero {r c : ℕ} (h : (r, c) ∉ lam ∨ (r, c) ∈ μ) :
    benderKnuthEntry T i r c = 0 := by
  have hf : ¬ BenderKnuthFree T i r c := fun hf => h.elim (fun h' => h' hf.mem) hf.notMem
  rw [benderKnuthEntry_of_not_benderKnuthFree hf, T.entry_eq_zero h]

variable (T i)

/-- The Bender–Knuth involution exchanging the roles of `i` and `i + 1` (proof of
Theorem 7.10.2, p. 311). -/
noncomputable def benderKnuth : SkewSemistandardYoungTableau lam μ where
  inner_le := T.inner_le
  entry := benderKnuthEntry T i
  row_weak' := benderKnuthEntry_row_weak
  col_strict' := benderKnuthEntry_col_strict
  zeros' := benderKnuthEntry_eq_zero

variable {T i}

/-- The entries of `benderKnuth T i` are given by `benderKnuthEntry T i`. -/
@[simp]
theorem benderKnuth_apply (r c : ℕ) : benderKnuth T i r c = benderKnuthEntry T i r c := rfl

/-- The Bender–Knuth image has the same free cells. -/
@[simp]
theorem benderKnuthFree_benderKnuth {r c : ℕ} :
    BenderKnuthFree (benderKnuth T i) i r c ↔ BenderKnuthFree T i r c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hf
    have hv : benderKnuth T i r c = T r c := benderKnuthEntry_of_not_benderKnuthFree hf
    have hT : T r c = i ∨ T r c = i + 1 := hv ▸ h.entry
    rcases hT with hT | hT
    · have hp := benderKnuthPairedDown_of_not_benderKnuthFree h.mem h.notMem hT hf
      have hv' : benderKnuth T i (r + 1) c = T (r + 1) c :=
        benderKnuthEntry_of_not_benderKnuthFree hp.not_benderKnuthFree_succ
      exact h.2.2.2 (Or.inl ⟨h.notMem, hv.trans hT, hp.2.2.1, hv'.trans hp.2.2.2⟩)
    · obtain ⟨r', rfl, hp⟩ := benderKnuthPairedDown_pred_of_not_benderKnuthFree h.mem h.notMem hT hf
      have hv' : benderKnuth T i r' c = T r' c :=
        benderKnuthEntry_of_not_benderKnuthFree hp.not_benderKnuthFree
      exact h.2.2.2 (Or.inr ⟨r', rfl, hp.1, hv'.trans hp.2.1, hp.2.2.1, hv.trans hT⟩)
  · refine ⟨h.mem, h.notMem, benderKnuthEntry_eq_or_of_benderKnuthFree h, ?_⟩
    rintro (⟨-, hv, hl, hv'⟩ | ⟨r', rfl, hm, hv, hl, hv'⟩)
    · by_cases f : BenderKnuthFree T i (r + 1) c
      · have := h.eq_of_col f
        omega
      · have hv'' : T (r + 1) c = i + 1 := 
          (benderKnuthEntry_of_not_benderKnuthFree f).symm.trans hv'
        obtain ⟨r'', hr, hp⟩ := benderKnuthPairedDown_pred_of_not_benderKnuthFree hl
          (notMem_of_notMem h.notMem (Nat.le_add_right r 1) le_rfl) hv'' f
        obtain rfl : r'' = r := by omega
        exact hp.not_benderKnuthFree h
    · by_cases f : BenderKnuthFree T i r' c
      · have := h.eq_of_col f
        omega
      · have hv'' : T r' c = i := (benderKnuthEntry_of_not_benderKnuthFree f).symm.trans hv
        exact (benderKnuthPairedDown_of_not_benderKnuthFree
          (lam.up_left_mem (Nat.le_add_right r' 1) le_rfl hl) hm hv''
          f).not_benderKnuthFree_succ h

/-- Each row of the Bender–Knuth image has the same free columns. -/
theorem setOf_benderKnuthFree_benderKnuth (r : ℕ) :
    {c | BenderKnuthFree (benderKnuth T i) i r c} = {c | BenderKnuthFree T i r c} :=
  Set.ext fun _ => benderKnuthFree_benderKnuth

/-- The Bender–Knuth image has the same reflection of free columns. -/
@[simp]
theorem benderKnuthMirror_benderKnuth (r c : ℕ) :
    benderKnuthMirror (benderKnuth T i) i r c = benderKnuthMirror T i r c := by
  simp only [benderKnuthMirror, benderKnuthLeft, benderKnuthRight,
      setOf_benderKnuthFree_benderKnuth]

/-- The Bender–Knuth map is an involution. -/
@[simp]
theorem benderKnuth_benderKnuth : benderKnuth (benderKnuth T i) i = T := by
  refine DFunLike.coe_injective (funext fun r => funext fun c => ?_)
  change benderKnuthEntry (benderKnuth T i) i r c = T r c
  by_cases h : BenderKnuthFree T i r c
  · rw [benderKnuthEntry_of_benderKnuthFree (benderKnuthFree_benderKnuth.2 h),
      benderKnuthMirror_benderKnuth, benderKnuth_apply,
      benderKnuthEntry_of_benderKnuthFree h.benderKnuthFree_benderKnuthMirror,
      h.benderKnuthMirror_benderKnuthMirror, Equiv.swap_apply_self]
  · rw [benderKnuthEntry_of_not_benderKnuthFree (fun h' => h (benderKnuthFree_benderKnuth.1 h')),
      benderKnuth_apply, benderKnuthEntry_of_not_benderKnuthFree h]

variable (T i)

open scoped Classical in
/-- The cell whose entry, with `i` and `i + 1` exchanged, is the entry of `benderKnuth T i` at `x`:
the mirror image of a free cell, the partner of a paired cell, and `x` itself otherwise. -/
noncomputable def benderKnuthPartner (x : ℕ × ℕ) : ℕ × ℕ :=
  if BenderKnuthFree T i x.1 x.2 then (x.1, benderKnuthMirror T i x.1 x.2)
  else if BenderKnuthPairedDown T i x.1 x.2 then (x.1 + 1, x.2)
  else if 0 < x.1 ∧ BenderKnuthPairedDown T i (x.1 - 1) x.2 then (x.1 - 1, x.2)
  else x

variable {T i}

/-- On a cell `(r, c)` of `λ/μ` exactly one of the four cases of `benderKnuthPartner` occurs. -/
theorem benderKnuthPartner_cases {r c : ℕ} (hl : (r, c) ∈ lam) (hm : (r, c) ∉ μ) :
    BenderKnuthFree T i r c ∨ (¬ BenderKnuthFree T i r c ∧ BenderKnuthPairedDown T i r c) ∨
      (¬ BenderKnuthFree T i r c ∧ ¬ BenderKnuthPairedDown T i r c ∧
        ∃ r', r = r' + 1 ∧ BenderKnuthPairedDown T i r' c) ∨
      (T r c ≠ i ∧ T r c ≠ i + 1) := by
  by_cases f : BenderKnuthFree T i r c
  · exact Or.inl f
  by_cases hv : T r c = i
  · exact Or.inr (Or.inl ⟨f, benderKnuthPairedDown_of_not_benderKnuthFree hl hm hv f⟩)
  by_cases hv' : T r c = i + 1
  · exact Or.inr (Or.inr (Or.inl
      ⟨f, fun hp => hv hp.2.1, benderKnuthPairedDown_pred_of_not_benderKnuthFree hl hm hv' f⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hv, hv'⟩))

/-- The partner of a free cell is its mirror image in its row. -/
theorem benderKnuthPartner_of_benderKnuthFree {r c : ℕ} (h : BenderKnuthFree T i r c) :
    benderKnuthPartner T i (r, c) = (r, benderKnuthMirror T i r c) := by
  rw [benderKnuthPartner, if_pos h]

/-- The partner of a cell holding `i` with `i + 1` below it is the cell below it. -/
theorem benderKnuthPartner_of_benderKnuthPairedDown {r c : ℕ} (hf : ¬ BenderKnuthFree T i r c)
    (h : BenderKnuthPairedDown T i r c) :
    benderKnuthPartner T i (r, c) = (r + 1, c) := by
  rw [benderKnuthPartner, if_neg hf, if_pos h]

/-- The partner of a cell holding `i + 1` with `i` above it is the cell above it. -/
theorem benderKnuthPartner_of_benderKnuthPairedDown_pred {r c : ℕ}
    (hf : ¬ BenderKnuthFree T i (r + 1) c) (hd : ¬ BenderKnuthPairedDown T i (r + 1) c)
    (h : BenderKnuthPairedDown T i r c) :
    benderKnuthPartner T i (r + 1, c) = (r, c) := by
  rw [benderKnuthPartner, if_neg hf, if_neg hd, if_pos ⟨Nat.succ_pos r, h⟩, Nat.add_sub_cancel]

/-- A cell holding neither `i` nor `i + 1` is its own partner. -/
theorem benderKnuthPartner_of_ne_of_ne {r c : ℕ} (h₁ : T r c ≠ i) (h₂ : T r c ≠ i + 1) :
    benderKnuthPartner T i (r, c) = (r, c) := by
  have hf : ¬ BenderKnuthFree T i r c := fun hf => hf.entry.elim h₁ h₂
  have hd : ¬ BenderKnuthPairedDown T i r c := fun hd => h₁ hd.2.1
  have hu : ¬ (0 < r ∧ BenderKnuthPairedDown T i (r - 1) c) := by
    rintro ⟨hr, hp⟩
    have := hp.2.2.2
    rw [Nat.sub_add_cancel hr] at this
    exact h₂ this
  rw [benderKnuthPartner, if_neg hf, if_neg hd, if_neg hu]

/-- The cell below a cell holding `i` with `i + 1` below it is not paired downwards. -/
theorem BenderKnuthPairedDown.not_benderKnuthPairedDown_succ {r c : ℕ}
    (h : BenderKnuthPairedDown T i r c) :
    ¬ BenderKnuthPairedDown T i (r + 1) c := fun h' => by
  have a := h.2.2.2
  have b := h'.2.1
  omega

/-- The partner of a cell of `λ/μ` is a cell of `λ/μ`. -/
theorem benderKnuthPartner_mem {x : ℕ × ℕ} (hl : x ∈ lam) (hm : x ∉ μ) :
    benderKnuthPartner T i x ∈ lam ∧ benderKnuthPartner T i x ∉ μ := by
  obtain ⟨r, c⟩ := x
  rcases benderKnuthPartner_cases (T := T) (i := i) hl hm with
    h | ⟨hf, h⟩ | ⟨hf, hd, r', rfl, h⟩ | ⟨h₁, h₂⟩
  · rw [benderKnuthPartner_of_benderKnuthFree h]
    exact ⟨h.benderKnuthFree_benderKnuthMirror.mem, h.benderKnuthFree_benderKnuthMirror.notMem⟩
  · rw [benderKnuthPartner_of_benderKnuthPairedDown hf h]
    exact ⟨h.2.2.1, notMem_of_notMem hm (Nat.le_add_right r 1) le_rfl⟩
  · rw [benderKnuthPartner_of_benderKnuthPairedDown_pred hf hd h]
    exact ⟨lam.up_left_mem (Nat.le_add_right r' 1) le_rfl hl, h.1⟩
  · rw [benderKnuthPartner_of_ne_of_ne h₁ h₂]
    exact ⟨hl, hm⟩

/-- On the cells of `λ/μ`, `benderKnuthPartner` is an involution. -/
theorem benderKnuthPartner_benderKnuthPartner {x : ℕ × ℕ} (hl : x ∈ lam) (hm : x ∉ μ) :
    benderKnuthPartner T i (benderKnuthPartner T i x) = x := by
  obtain ⟨r, c⟩ := x
  rcases benderKnuthPartner_cases (T := T) (i := i) hl hm with
    h | ⟨hf, h⟩ | ⟨hf, hd, r', rfl, h⟩ | ⟨h₁, h₂⟩
  · rw [benderKnuthPartner_of_benderKnuthFree h,
      benderKnuthPartner_of_benderKnuthFree h.benderKnuthFree_benderKnuthMirror,
      h.benderKnuthMirror_benderKnuthMirror]
  · rw [benderKnuthPartner_of_benderKnuthPairedDown hf h,
      benderKnuthPartner_of_benderKnuthPairedDown_pred h.not_benderKnuthFree_succ
          h.not_benderKnuthPairedDown_succ h]
  · rw [benderKnuthPartner_of_benderKnuthPairedDown_pred hf hd h,
      benderKnuthPartner_of_benderKnuthPairedDown h.not_benderKnuthFree h]
  · rw [benderKnuthPartner_of_ne_of_ne h₁ h₂, benderKnuthPartner_of_ne_of_ne h₁ h₂]

/-- At a cell `x` of `λ/μ`, `benderKnuthEntry` is the entry of `T` at the partner of `x` with `i`
and `i + 1` exchanged. -/
theorem benderKnuthEntry_eq_swap_benderKnuthPartner {x : ℕ × ℕ} (hl : x ∈ lam) (hm : x ∉ μ) :
    benderKnuthEntry T i x.1 x.2 =
      Equiv.swap i (i + 1) (T (benderKnuthPartner T i x).1 (benderKnuthPartner T i x).2) := by
  obtain ⟨r, c⟩ := x
  rcases benderKnuthPartner_cases (T := T) (i := i) hl hm with
    h | ⟨hf, h⟩ | ⟨hf, hd, r', rfl, h⟩ | ⟨h₁, h₂⟩
  · rw [benderKnuthPartner_of_benderKnuthFree h, benderKnuthEntry_of_benderKnuthFree h]
  · rw [benderKnuthPartner_of_benderKnuthPairedDown hf h,
      benderKnuthEntry_of_not_benderKnuthFree hf]
    simp only
    rw [h.2.1, h.2.2.2, Equiv.swap_apply_right]
  · rw [benderKnuthPartner_of_benderKnuthPairedDown_pred hf hd h,
      benderKnuthEntry_of_not_benderKnuthFree hf]
    simp only
    rw [h.2.1, h.2.2.2, Equiv.swap_apply_left]
  · rw [benderKnuthPartner_of_ne_of_ne h₁ h₂, 
      benderKnuthEntry_of_not_benderKnuthFree (fun hf => hf.entry.elim h₁ h₂),
      Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- The Bender–Knuth map exchanges the multiplicities of `i` and `i + 1`. -/
theorem content_benderKnuth (k : ℕ) :
    (benderKnuth T i).content k = T.content (Equiv.swap i (i + 1) k) := by
  unfold content
  refine Finset.card_nbij' (benderKnuthPartner T i) (benderKnuthPartner T i) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
      Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨⟨hl, hm⟩, hk⟩ := hx
    refine ⟨benderKnuthPartner_mem hl hm, ?_⟩
    rw [benderKnuth_apply, benderKnuthEntry_eq_swap_benderKnuthPartner hl hm] at hk
    rw [← hk, Equiv.swap_apply_self]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
      Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨⟨hl, hm⟩, hk⟩ := hx
    obtain ⟨hl', hm'⟩ := benderKnuthPartner_mem (T := T) (i := i) hl hm
    refine ⟨⟨hl', hm'⟩, ?_⟩
    rw [benderKnuth_apply, benderKnuthEntry_eq_swap_benderKnuthPartner hl' hm',
      benderKnuthPartner_benderKnuthPartner hl hm, hk, Equiv.swap_apply_self]
  all_goals
    intro x hx
    simp only [Finset.coe_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
      Set.mem_ofPred_eq] at hx
    exact benderKnuthPartner_benderKnuthPartner hx.1.1 hx.1.2


end SkewSemistandardYoungTableau

open SkewSemistandardYoungTableau in
/-- `K_{λ/μ, α}` is invariant under exchanging `α i` and `α (i + 1)` (proof of Theorem 7.10.2,
p. 311), by the Bender–Knuth involution. -/
theorem skewKostka_eq_of_swap {lam μ : YoungDiagram} (i : ℕ) {α β : ℕ →₀ ℕ}
    (h : ∀ k, β k = α (Equiv.swap i (i + 1) k)) : skewKostka lam μ α = skewKostka lam μ β :=
  Nat.card_congr
    { toFun := fun T => ⟨benderKnuth T.1 i, fun k => by rw [content_benderKnuth, T.2, h]⟩
      invFun := fun T =>
        ⟨benderKnuth T.1 i, fun k => by rw [content_benderKnuth, T.2, h, Equiv.swap_apply_self]⟩
      left_inv := fun T => Subtype.ext benderKnuth_benderKnuth
      right_inv := fun T => Subtype.ext benderKnuth_benderKnuth }

/-- Every tableau of shape `λ/μ` and type `d` has `|λ/μ|` entries: `d` has degree `|λ/μ|`. -/
theorem SkewSemistandardYoungTableau.degree_eq_card {lam μ : YoungDiagram}
    (T : SkewSemistandardYoungTableau lam μ) {d : ℕ →₀ ℕ} (hT : ∀ k, T.content k = d k) :
    d.degree = (lam.cells \ μ.cells).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => T x.1 x.2) (t := d.support)]
  · rw [Finsupp.degree]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hT k]
    rfl
  · intro x hx
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, ← hT]
    unfold content
    refine (Finset.card_pos.2 ⟨x, ?_⟩).ne'
    exact Finset.mem_filter.2 ⟨hx, rfl⟩

/-- The coefficients of `s_{λ/μ}` vanish off degree `|λ/μ|`. -/
theorem coeff_skewSchurFun_eq_zero (R : Type*) [CommRing R] {lam μ : YoungDiagram}
    {d : ℕ →₀ ℕ} (hd : d.degree ≠ (lam.cells \ μ.cells).card) :
    coeff d (skewSchurFun R lam μ) = 0 := by
  have : IsEmpty {T : SkewSemistandardYoungTableau lam μ // ∀ k, T.content k = d k} :=
    ⟨fun T => hd (T.1.degree_eq_card T.2)⟩
  change ((skewKostka lam μ d : ℕ) : R) = 0
  rw [skewKostka, Nat.card_of_isEmpty, Nat.cast_zero]

/-- `s_{λ/μ}` is invariant under the exchange of `x_i` and `x_{i+1}`. -/
theorem renameEquiv_swap_skewSchurFun (R : Type*) [CommRing R] (lam μ : YoungDiagram) (i : ℕ) :
    renameEquiv R (Equiv.swap i (i + 1)) (skewSchurFun R lam μ) = skewSchurFun R lam μ := by
  set σ := Equiv.swap i (i + 1) with hσ
  ext d
  obtain ⟨x, rfl⟩ : ∃ x, d = Finsupp.embDomain σ.toEmbedding x := by
    refine ⟨Finsupp.equivMapDomain σ d, ?_⟩
    ext k
    rw [Finsupp.embDomain_eq_mapDomain, Equiv.coe_toEmbedding,
      ← Finsupp.equivMapDomain_eq_mapDomain]
    simp [hσ, Equiv.swap_apply_self]
  change coeff _ (rename σ.toEmbedding _) = _
  rw [coeff_embDomain_rename]
  change ((skewKostka lam μ x : ℕ) : R) = (skewKostka lam μ _ : R)
  congr 1
  refine skewKostka_eq_of_swap i fun k => ?_
  conv_lhs => rw [← Equiv.swap_apply_self i (i + 1) k]
  exact Finsupp.embDomain_apply_self σ.toEmbedding x (σ k)

/-- **Theorem 7.10.2.** For any skew shape `λ/μ` (`μ ⊆ λ`), `s_{λ/μ} ∈ Λ^{|λ/μ|}_R`. The
hypothesis `hswap` is `mem_permInvariant_iff_renameEquiv_swap`; the hypothesis `μ ≤ λ` is not
needed, since `s_{λ/μ} = 0` otherwise. -/
theorem skewSchurFun_mem_symmetricFunctionsDeg_aux (R : Type*) [CommRing R]
    (hswap : ∀ f : MvPowerSeries ℕ R,
      f ∈ permInvariant R ↔ ∀ i : ℕ, renameEquiv R (Equiv.swap i (i + 1)) f = f)
    {lam μ : YoungDiagram} (_h : μ ≤ lam) :
    skewSchurFun R lam μ ∈ symmetricFunctionsDeg R (lam.cells \ μ.cells).card := by
  have hhom : skewSchurFun R lam μ ∈ homogeneousSeries R (lam.cells \ μ.cells).card := by
    change LinearMap.id _ = homogeneousComponent _ _
    ext d
    rw [coeff_homogeneousComponent, LinearMap.id_apply]
    split_ifs with hd
    · rfl
    · exact coeff_skewSchurFun_eq_zero R hd
  refine ⟨⟨(hswap _).2 fun i => renameEquiv_swap_skewSchurFun R lam μ i,
    ⟨(lam.cells \ μ.cells).card, fun d hd => coeff_skewSchurFun_eq_zero R hd.ne'⟩⟩, hhom⟩

end EnumerativeCombinatorics
