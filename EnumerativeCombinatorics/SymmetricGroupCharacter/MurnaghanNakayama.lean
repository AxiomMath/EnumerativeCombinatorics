/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Bialternant.Alternant
public import EnumerativeCombinatorics.SymmetricFunction.Bialternant
public import EnumerativeCombinatorics.YoungTableau.PartitionYoungDiagram
public import EnumerativeCombinatorics.SymmetricGroupCharacter.BorderStrip
public import EnumerativeCombinatorics.Partition.Dominance
public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.Partition.Basic
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.SymmetricFunction.Omega.PowerSum

/-!
# Multiplying a Schur function by a power sum

Theorem 7.17.1 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), p. 345:

* `schurFun_mul_psumFun`: (7.72), `s_μ p_r = ∑_λ (-1)^{ht(λ/μ)} s_λ`, summed over the partitions
  `λ ⊇ μ` for which `λ/μ` is a border strip of size `r`, for every `r ∈ ℕ` (with `p_0 = 1` and the
  empty border strip of height `0`), over any commutative ring;

together with the two steps of the book's proof in `n` variables: the Vandermonde alternant
`a_δ` is a non-zero-divisor (`alternant_staircase_mem_nonZeroDivisors`), and the sum
`∑_j a_{μ+δ+rεⱼ}` of (7.73) regroups into `∑_λ (-1)^{ht(λ/μ)} a_{λ+δ}`
(`sum_alternant_add_single_eq_sum_borderStrip`). The book's row `i`
and variable `xᵢ` are the Lean row `i - 1` and variable `X (i - 1)`.

## Adding a border strip to `μ + δ`

The step of the proof of Theorem 7.17.1 of Stanley, *Enumerative Combinatorics* Vol. 2, p. 345:
if `λ/μ` is a border strip in rows `a, …, b`, then sorting the exponent vector `μ + δ + c ε_b`
moves its entry `b` up to position `a`, by the cycle `(a a+1 … b)` of sign `(-1)^{b-a}`, and
the result is `λ + δ`, where `c = λ_a - μ_b + (b - a)`. Conversely, when `μ + δ + r ε_b` has
distinct entries, inserting its entry `b` at its place produces such a `λ`.

## The alternant identity behind Theorem 7.17.1

The combinatorial core of the proof of Theorem 7.17.1 of Stanley, *Enumerative Combinatorics*
Vol. 2 (Cambridge, 1999), pp. 345-346: the sum `∑_j a_{μ+δ+rεⱼ}` of (7.73) regroups into
`∑_λ (-1)^{ht(λ/μ)} a_{λ+δ}`, over the partitions `λ` for which `λ/μ` is a border strip of size
`r`. The book's row `i` and variable `xᵢ` are the Lean row `i - 1` and variable `X (i - 1)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {p q : ℕ → ℕ} {a b c n : ℕ}

/-- Precomposing with the cycle `(a a+1 … b)` moves entry `b` of `v` to position `a` and shifts
the entries `a, …, b - 1` one step down. -/
theorem comp_cycleIcc_eq (hab : a ≤ b) (hb : b < n) {v w : ℕ → ℕ}
    (h1 : ∀ k, k < a ∨ b < k → w k = v k) (h2 : ∀ k, a ≤ k → k < b → w (k + 1) = v k)
    (h3 : w a = v b) :
    (fun i : Fin n => w i) ∘ Fin.cycleIcc ⟨a, hab.trans_lt hb⟩ ⟨b, hb⟩ = fun i : Fin n => v i := by
  have : NeZero n := ⟨by omega⟩
  funext k
  simp only [Function.comp_apply]
  rcases lt_or_ge (k : ℕ) a with hk | hk
  · rw [Fin.cycleIcc_of_lt (show k < ⟨a, hab.trans_lt hb⟩ from hk)]
    exact h1 _ (Or.inl hk)
  rcases lt_or_ge b (k : ℕ) with hk' | hk'
  · rw [Fin.cycleIcc_of_gt (show (⟨b, hb⟩ : Fin n) < k from hk')]
    exact h1 _ (Or.inr hk')
  rcases hk'.lt_or_eq with hk' | hk'
  · rw [Fin.cycleIcc_of_ge_of_lt (show (⟨a, hab.trans_lt hb⟩ : Fin n) ≤ k from hk)
      (show k < ⟨b, hb⟩ from hk'), Fin.val_add_one_of_lt' (by omega)]
    exact h2 _ hk hk'
  · have : k = ⟨b, hb⟩ := Fin.ext hk'
    subst this
    rw [Fin.cycleIcc_of_last (Fin.mk_le_mk.2 hab)]
    exact h3

/-- Under the strip row data, `λ + δ ∘ (a a+1 … b) = μ + δ + c ε_b` with
`c = λ_a + (b - a) - μ_b`. -/
theorem IsStripRows.comp_cycleIcc_eq (h : IsStripRows p q a b) (hb : b < n)
    (hc : q a + (b - a) = p b + c) :
    (fun i : Fin n => q i + staircase n i) ∘ Fin.cycleIcc ⟨a, h.1.trans_lt hb⟩ ⟨b, hb⟩ =
      fun i : Fin n => p i + staircase n i + if (i : ℕ) = b then c else 0 := by
  obtain ⟨hab, -, hout, hin⟩ := h
  refine EnumerativeCombinatorics.comp_cycleIcc_eq hab hb
    (v := fun k => p k + (n - 1 - k) + if k = b then c else 0)
    (w := fun k => q k + (n - 1 - k)) (fun k hk => ?_) (fun k hk hk' => ?_) ?_
  · have : k ≠ b := by omega
    simp only [hout k hk, this, if_false, add_zero]
  · have : k ≠ b := by omega
    simp only [hin (k + 1) (by omega) (by omega), this, if_false, add_zero, Nat.add_sub_cancel]
    omega
  · simp only [if_true]
    omega

/-- Under the strip row data, the row lengths of `λ` exceed those of `μ` by `c` in total. -/
theorem IsStripRows.sum_range_eq (h : IsStripRows p q a b) (hb : b < n)
    (hc : q a + (b - a) = p b + c) : ∑ i ∈ range n, q i = ∑ i ∈ range n, p i + c := by
  have key := congrArg (fun f : Fin n → ℕ => ∑ i, f i) (h.comp_cycleIcc_eq hb hc)
  simp only [Function.comp_apply] at key
  rw [Equiv.sum_comp (Fin.cycleIcc _ _) (fun i : Fin n => q i + staircase n i)] at key
  simp only [sum_add_distrib] at key
  have hsum : ∑ i : Fin n, (if (i : ℕ) = b then c else 0) = c := by
    rw [Fintype.sum_eq_single ⟨b, hb⟩ fun i hi => if_neg fun h => hi (Fin.ext h)]
    simp
  rw [hsum] at key
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  omega

variable (R : Type*) [CommRing R]

/-- Under the strip row data, `a_{μ+δ+cε_b} = (-1)^{b-a} a_{λ+δ}`. -/
theorem IsStripRows.alternant_eq (h : IsStripRows p q a b) (hb : b < n)
    (hc : q a + (b - a) = p b + c) :
    alternant R (fun i : Fin n => p i + staircase n i + if (i : ℕ) = b then c else 0) =
      (-1 : R) ^ (b - a) • alternant R (fun i : Fin n => q i + staircase n i) := by
  rw [← h.comp_cycleIcc_eq hb hc, (rename_alternant_and_alternant_comp R _ _).2,
    Fin.sign_cycleIcc_of_le (Fin.mk_le_mk.2 h.1)]
  simp

/-- When `μ + δ + r ε_j` (in `n > j` variables, `r ≥ 1`) has distinct entries, inserting its
entry `j` at its place gives the row lengths `λ` of a border strip `λ/μ` with bottom row `j`. -/
theorem exists_isStripRows_of_injective (hp : Antitone p) (hpn : ∀ i, n ≤ i → p i = 0)
    {j r : ℕ} (hj : j < n) (hr : 0 < r)
    (hinj : Function.Injective
      fun i : Fin n => p i + staircase n i + if (i : ℕ) = j then r else 0) :
    ∃ q : ℕ → ℕ, Antitone q ∧ (∀ i, n ≤ i → q i = 0) ∧
      ∃ a, IsStripRows p q a j ∧ q a + (j - a) = p j + r := by
  classical
  have hex : ∃ i, p i + j < p j + r + i := ⟨j, by omega⟩
  set a := Nat.find hex with ha_def
  have ha : p a + j < p j + r + a := Nat.find_spec hex
  have haj : a ≤ j := Nat.find_min' hex (show p j + j < p j + r + j by omega)
  have hstrict : 0 < a → p j + r + a ≤ p (a - 1) + j := by
    intro ha0
    have hmin : ¬ p (a - 1) + j < p j + r + (a - 1) := Nat.find_min hex (by omega)
    have hne := hinj.ne (a₁ := ⟨a - 1, by omega⟩) (a₂ := ⟨j, hj⟩)
      (fun h => absurd (Fin.mk.inj_iff.1 h) (by omega))
    simp only [staircase, show a - 1 ≠ j by omega, if_false, if_true] at hne
    omega
  set q : ℕ → ℕ := fun i =>
    if i < a ∨ j < i then p i else if i = a then p j + r + a - j else p (i - 1) + 1 with hq_def
  have hq_out : ∀ i, i < a ∨ j < i → q i = p i := fun i hi => if_pos hi
  have hq_a : q a = p j + r + a - j := by
    simp only [hq_def, lt_irrefl, false_or, show ¬ j < a by omega, if_false, if_true]
  have hq_in : ∀ i, a < i → i ≤ j → q i = p (i - 1) + 1 := by
    intro i hai hij
    simp only [hq_def]
    rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨q, antitone_nat_of_succ_le fun i => ?_, fun i hi => ?_, a,
    ⟨haj, by rw [hq_a]; omega, hq_out, hq_in⟩, by rw [hq_a]; omega⟩
  · have h1 : p (i + 1) ≤ p i := hp (Nat.le_succ i)
    rcases lt_or_ge (i + 1) a with hi | hi
    · rw [hq_out _ (Or.inl hi), hq_out _ (Or.inl (by omega))]
      exact h1
    rcases hi.eq_or_lt with hi | hi
    · rw [← hi, hq_a, hq_out _ (Or.inl (by omega))]
      have := hstrict (by omega)
      rw [hi, Nat.add_sub_cancel] at this
      omega
    rcases lt_or_ge i j with hij | hij
    · rw [hq_in (i + 1) (by omega) (by omega), Nat.add_sub_cancel]
      rcases (show a ≤ i by omega).eq_or_lt with hai | hai
      · rw [← hai, hq_a]
        rw [← hai] at h1
        omega
      · rw [hq_in i hai (by omega)]
        have := hp (Nat.sub_le i 1)
        omega
    rw [hq_out (i + 1) (Or.inr (by omega))]
    rcases hij.eq_or_lt with hij | hij
    · rcases (show a ≤ i by omega).eq_or_lt with hai | hai
      · rw [← hai, hq_a]
        rw [← hai] at h1
        omega
      · rw [hq_in i hai (by omega)]
        have := hp (Nat.sub_le i 1)
        omega
    · rw [hq_out i (Or.inr hij)]
      exact h1
  · rw [hq_out i (Or.inr (by omega))]
    exact hpn i hi

/-- The strip row data and the size `c` of the strip determine the top row `a`: it is the least
row `i` with `μ_i + b < μ_b + c + i`. -/
theorem IsStripRows.top_spec (hp : Antitone p) (hq : Antitone q) (h : IsStripRows p q a b)
    (hc : q a + (b - a) = p b + c) :
    (∀ i, i < a → p b + c + i < p i + b) ∧ p a + b < p b + c + a := by
  obtain ⟨hab, ha, hout, -⟩ := h
  refine ⟨fun i hi => ?_, by omega⟩
  have h1 : p (a - 1) ≤ p i := hp (by omega)
  have h2 : q a ≤ q (a - 1) := hq (Nat.sub_le a 1)
  rw [hout (a - 1) (Or.inl (by omega))] at h2
  omega

/-- Two border strips over `μ` with the same bottom row and the same size are equal. -/
theorem IsStripRows.eq_of_bottom {q' : ℕ → ℕ} {a' : ℕ} (hp : Antitone p) (hq : Antitone q)
    (hq' : Antitone q') (h : IsStripRows p q a b) (h' : IsStripRows p q' a' b)
    (hc : q a + (b - a) = p b + c) (hc' : q' a' + (b - a') = p b + c) : q = q' := by
  obtain ⟨hlt, ha⟩ := h.top_spec hp hq hc
  obtain ⟨hlt', ha'⟩ := h'.top_spec hp hq' hc'
  have haa : a = a' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt'' | hlt''
    · have := hlt' a hlt''
      omega
    · have := hlt a' hlt''
      omega
  subst haa
  funext i
  obtain ⟨hab, -, hout, hin⟩ := h
  obtain ⟨-, -, hout', hin'⟩ := h'
  by_cases hi : i < a ∨ b < i
  · rw [hout i hi, hout' i hi]
  by_cases hia : i = a
  · subst hia
    omega
  · rw [hin i (by omega) (by omega), hin' i (by omega) (by omega)]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable (R : Type*) [CommRing R]

open Classical in
/-- The combinatorial core of the proof of Theorem 7.17.1 (pp. 345-346): in `n ≥ ℓ(μ) + r`
variables, with `r ≥ 1` and `δ = (n - 1, …, 1, 0)`,
`∑_{j=1}^{n} a_{μ+δ+rεⱼ} = ∑_λ (-1)^{ht(λ/μ)} a_{λ+δ}`, summed over the partitions `λ ⊢ |μ| + r`
for which `λ/μ` is a border strip. -/
@[enumerative_combinatorics "lem_7_17_p345_sum_alternant_borderStrip"]
theorem sum_alternant_add_single_eq_sum_borderStrip {m : ℕ} (μ : m.Partition) {n r : ℕ}
    (hr : 0 < r) (hn : μ.parts.card + r ≤ n) :
    ∑ j : Fin n, alternant R (fun i => partitionPart μ i + staircase n i + if i = j then r else 0) =
      ∑ lam : (m + r).Partition,
        (if IsBorderStrip (youngDiagramOf lam) (youngDiagramOf μ) then
          (-1 : R) ^ cellsHeight ((youngDiagramOf lam).cells \ (youngDiagramOf μ).cells)
        else 0) • alternant R (fun i => partitionPart lam i + staircase n i) := by
  classical
  set p := partitionPart μ with hp_def
  have hp : Antitone p := antitone_partitionPart μ
  have hpn : ∀ i, n ≤ i → p i = 0 := fun i hi => partitionPart_eq_zero μ (by omega)
  have hpsum : ∀ N, n ≤ N → ∑ i ∈ range N, p i = m := fun N hN =>
    sum_partitionPart μ fun i hi => hpn i (by omega)
  -- the cells of `λ/μ`
  have hS : ∀ (lam : (m + r).Partition) (x : ℕ × ℕ),
      x ∈ (youngDiagramOf lam).cells \ (youngDiagramOf μ).cells ↔
        p x.1 ≤ x.2 ∧ x.2 < partitionPart lam x.1 := by
    intro lam x
    rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_youngDiagramOf_iff,
      mem_youngDiagramOf_iff, ← hp_def]
    omega
  -- a border strip `λ/μ` in rows `a, …, b` has `r` cells
  have hsize : ∀ (lam : (m + r).Partition) a b, IsStripRows p (partitionPart lam) a b →
      partitionPart lam a + (b - a) = p b + r := by
    intro lam a b h
    have hc : partitionPart lam a + (b - a) =
        p b + (partitionPart lam a + (b - a) - p b) := by
      have := h.2.1
      have := hp h.1
      omega
    have hsum := h.sum_range_eq (n := n + b + 1) (by omega) hc
    rw [sum_partitionPart lam (N := n + b + 1) fun i hi => by
        rw [h.2.2.1 i (Or.inr (by omega))]
        exact hpn i (by omega),
      hpsum _ (by omega)] at hsum
    omega
  -- its bottom row is one of the `n` rows
  have hbot : ∀ (lam : (m + r).Partition) a b, IsStripRows p (partitionPart lam) a b → b < n := by
    intro lam a b h
    have hs := hsize lam a b h
    have hpa := hp h.1
    have hpq := h.2.1
    have ha : a ≤ μ.parts.card := by
      by_contra ha
      have h1 := antitone_partitionPart lam (Nat.sub_le a 1)
      rw [h.2.2.1 (a - 1) (Or.inl (by omega)), hp_def,
        partitionPart_eq_zero μ (by omega)] at h1
      omega
    omega
  -- a row datum with bottom row `j` makes `λ/μ` a border strip
  have hQ_BS : ∀ (j : Fin n) (lam : (m + r).Partition),
      (∃ a, IsStripRows p (partitionPart lam) a j) →
        IsBorderStrip (youngDiagramOf lam) (youngDiagramOf μ) := by
    rintro j lam ⟨a, h⟩
    refine ⟨YoungDiagram.cells_subset_iff.1 fun x hx => ?_, h.isBorderStripCells hp (hS lam)⟩
    rw [YoungDiagram.mem_cells, mem_youngDiagramOf_iff] at hx ⊢
    exact lt_of_lt_of_le hx (h.le hp x.1)
  -- every border strip `λ/μ` of size `r ≥ 1` has row data with bottom row `j < n`
  have hBS_Q : ∀ lam : (m + r).Partition,
      IsBorderStrip (youngDiagramOf lam) (youngDiagramOf μ) →
        ∃ j : Fin n, ∃ a, IsStripRows p (partitionPart lam) a j := by
    rintro lam ⟨hle, hB⟩
    have hpq : ∀ i, p i ≤ partitionPart lam i := by
      intro i
      by_contra hi
      have hmem : (i, partitionPart lam i) ∈ (youngDiagramOf μ).cells := by
        rw [YoungDiagram.mem_cells, mem_youngDiagramOf_iff]
        exact Nat.lt_of_not_le hi
      have := YoungDiagram.cells_subset_iff.2 hle hmem
      rw [YoungDiagram.mem_cells, mem_youngDiagramOf_iff] at this
      exact lt_irrefl _ this
    have hne : ((youngDiagramOf lam).cells \ (youngDiagramOf μ).cells).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hne
      have := card_le_card hne
      rw [card_cells_youngDiagramOf, card_cells_youngDiagramOf] at this
      omega
    obtain ⟨a, b, h⟩ :=
      exists_isStripRows hp (antitone_partitionPart lam) hpq (hS lam) hB hne
    exact ⟨⟨b, hbot lam a b h⟩, a, h⟩
  -- the bottom row is unique
  have hQ_j : ∀ (j j' : Fin n) (lam : (m + r).Partition),
      (∃ a, IsStripRows p (partitionPart lam) a j) →
        (∃ a, IsStripRows p (partitionPart lam) a j') → j = j' := by
    rintro j j' lam ⟨a, h⟩ ⟨a', h'⟩
    have h1 := (h'.lt_iff hp j).1 ((h.lt_iff hp j).2 ⟨h.1, le_rfl⟩)
    have h2 := (h.lt_iff hp j').1 ((h'.lt_iff hp j').2 ⟨h'.1, le_rfl⟩)
    exact Fin.ext (by omega)
  -- a border strip of size `r` is determined by its bottom row
  have hQ_lam : ∀ (j : Fin n) (lam lam' : (m + r).Partition),
      (∃ a, IsStripRows p (partitionPart lam) a j) →
        (∃ a, IsStripRows p (partitionPart lam') a j) → lam = lam' := by
    rintro j lam lam' ⟨a, h⟩ ⟨a', h'⟩
    exact partitionPart_injective _ (h.eq_of_bottom hp (antitone_partitionPart lam)
      (antitone_partitionPart lam') h' (hsize lam a j h) (hsize lam' a' j h'))
  have hα : ∀ j : Fin n, (fun i : Fin n => p i + staircase n i + if i = j then r else 0) =
      fun i : Fin n => p i + staircase n i + if (i : ℕ) = j then r else 0 := by
    intro j
    funext i
    simp only [Fin.val_inj]
  -- distinct exponents give a border strip with bottom row `j`
  have hexists : ∀ j : Fin n,
      Function.Injective (fun i : Fin n => p i + staircase n i + if i = j then r else 0) →
        ∃ lam : (m + r).Partition, ∃ a, IsStripRows p (partitionPart lam) a j := by
    intro j hinj
    rw [hα j] at hinj
    obtain ⟨q, hq, hqn, a, h, hs⟩ := exists_isStripRows_of_injective hp hpn j.2 hr hinj
    obtain ⟨lam, hlam⟩ := exists_partitionPart_eq hq hqn (k := m + r)
      (by rw [h.sum_range_eq j.2 hs, hpsum n le_rfl])
    exact ⟨lam, a, hlam ▸ h⟩
  -- the term of `j` is the term of the border strip with bottom row `j`, if any
  have hj : ∀ j : Fin n,
      alternant R (fun i => p i + staircase n i + if i = j then r else 0) =
        ∑ lam : (m + r).Partition,
          (if ∃ a, IsStripRows p (partitionPart lam) a j then
            (-1 : R) ^ cellsHeight ((youngDiagramOf lam).cells \ (youngDiagramOf μ).cells)
          else 0) • alternant R (fun i => partitionPart lam i + staircase n i) := by
    intro j
    by_cases hex : ∃ lam : (m + r).Partition, ∃ a, IsStripRows p (partitionPart lam) a j
    · obtain ⟨lam, a, h⟩ := hex
      rw [sum_eq_single lam (fun lam' _ hne => by
          rw [if_neg fun h' => hne (hQ_lam j lam' lam h' ⟨a, h⟩), zero_smul])
          (fun h => absurd (mem_univ lam) h),
        if_pos ⟨a, h⟩, h.cellsHeight_eq hp (hS lam), hα j,
        h.alternant_eq R j.2 (hsize lam a j h)]
    · rw [alternant_eq_zero_of_not_injective R fun hinj => hex (hexists j hinj)]
      exact (sum_eq_zero fun lam _ => by rw [if_neg fun h => hex ⟨lam, h⟩, zero_smul]).symm
  rw [sum_congr rfl fun j _ => hj j, sum_comm]
  refine sum_congr rfl fun lam _ => ?_
  rw [← sum_smul]
  congr 1
  by_cases hB : IsBorderStrip (youngDiagramOf lam) (youngDiagramOf μ)
  · obtain ⟨j, hjQ⟩ := hBS_Q lam hB
    rw [if_pos hB, sum_eq_single j (fun j' _ hne => if_neg fun h' => hne (hQ_j j' j lam h' hjQ))
      (fun h => absurd (mem_univ j) h), if_pos hjQ]
  · rw [if_neg hB]
    exact sum_eq_zero fun j _ => if_neg fun h => hB (hQ_BS j lam h)

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable (R : Type*) [CommRing R]

section PowerSums

/-- For `r ≥ 1`, the restriction of `p_r` to `n` variables is `∑ᵢ xᵢ^r`. -/
theorem restrictVars_psumFun_eq_sum_X_pow {r : ℕ} (hr : 0 < r) (n : ℕ) :
    restrictVars R n (psumFun R r) =
      ((∑ i : Fin n, MvPolynomial.X i ^ r : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) := by
  classical
  ext x
  rw [restrictVars, coeff_killCompl, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_X_pow]
  change (if r = 0 then _ else if ∃ i, _ = Finsupp.single i r then (1 : R) else 0) = _
  rw [if_neg hr.ne']
  by_cases h : ∃ i : Fin n, x = Finsupp.single i r
  · obtain ⟨i, rfl⟩ := h
    rw [if_pos ⟨_, Finsupp.embDomain_single _ _ _⟩, sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      rwa [Finsupp.single_left_inj hr.ne']
    · simp
  · rw [sum_eq_zero fun j _ => if_neg fun hj => h ⟨j, hj.symm⟩, if_neg]
    rintro ⟨k, hk⟩
    have hk' : k ∈ (Finsupp.embDomain Fin.valEmbedding x).support := by
      rw [hk, Finsupp.support_single _ hr.ne']
      exact mem_singleton_self k
    rw [Finsupp.support_embDomain, mem_map] at hk'
    obtain ⟨i, -, rfl⟩ := hk'
    rw [← Finsupp.embDomain_single] at hk
    exact h ⟨i, Finsupp.embDomain_injective _ hk⟩

end PowerSums

section Alternants

/-- Multiplying an alternant by `∑ᵢ xᵢ^r` adds `r` to each exponent in turn:
`a_α · ∑ᵢ xᵢ^r = ∑ⱼ a_{α + r εⱼ}`. -/
theorem alternant_mul_sum_X_pow {n : ℕ} (α : Fin n → ℕ) (r : ℕ) :
    alternant R α * ∑ i : Fin n, MvPolynomial.X i ^ r =
      ∑ j : Fin n, alternant R (fun i => α i + if i = j then r else 0) := by
  classical
  unfold alternant
  rw [sum_mul, sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [smul_mul_assoc, mul_sum, smul_sum]
  refine Fintype.sum_equiv w _ _ fun i => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  congr 3
  ext k
  simp [Finsupp.single_apply, eq_comm (a := i)]

end Alternants

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open MvPowerSeries Finset

variable (R : Type*) [CommRing R]

open Classical in
/-- The `n`-variable form of (7.72): for `μ ⊢ m`, `0 < r` and `m + r ≤ n`,
`s_μ(x_1, …, x_n) ∑ᵢ xᵢ^r = ∑_λ (-1)^{ht(λ/μ)} s_λ(x_1, …, x_n)`. -/
theorem schurPoly_mul_sum_X_pow {m : ℕ} (μ : m.Partition) {r : ℕ} (hr : 0 < r) {n : ℕ}
    (hn : m + r ≤ n) :
    schurPoly R n (youngDiagramOf μ) * ∑ i : Fin n, MvPolynomial.X i ^ r =
      ∑ lam : (m + r).Partition,
        (if IsBorderStrip (youngDiagramOf lam) (youngDiagramOf μ) then
          (-1 : R) ^ cellsHeight ((youngDiagramOf lam).cells \ (youngDiagramOf μ).cells)
        else 0) • schurPoly R n (youngDiagramOf lam) := by
  have hrows : ∀ {k : ℕ} (lam : k.Partition), k ≤ n → (youngDiagramOf lam).colLen 0 ≤ n :=
    fun lam hk => (colLen_zero_youngDiagramOf lam).trans_le ((card_parts_le lam).trans hk)
  have hshift : ∀ {k : ℕ} (lam : k.Partition),
      shiftedRows n (youngDiagramOf lam) = fun i : Fin n => partitionPart lam i + staircase n i :=
    fun lam => funext fun i => by simp [shiftedRows, rowLen_youngDiagramOf]
  rw [← sub_eq_zero, ← mul_left_mem_nonZeroDivisors_eq_zero_iff
    (alternant_staircase_mem_nonZeroDivisors R n), mul_sub, sub_eq_zero, ← mul_assoc,
    ← alternant_shiftedRows_eq_mul_schurPoly R (hrows μ (by omega)), hshift,
    alternant_mul_sum_X_pow, sum_alternant_add_single_eq_sum_borderStrip R μ hr
      (by have := card_parts_le μ; omega), mul_sum]
  refine sum_congr rfl fun lam _ => ?_
  rw [mul_smul_comm, ← alternant_shiftedRows_eq_mul_schurPoly R (hrows lam hn), hshift]

open Classical in
/-- **Theorem 7.17.1**, (7.72) (p. 345): for `μ ⊢ m` and `r ∈ ℕ`,
`s_μ p_r = ∑_λ (-1)^{ht(λ/μ)} s_λ`, summed over the partitions `λ ⊇ μ` for which `λ/μ` is a
border strip of size `r` (these are exactly the `λ ⊢ m + r` with `λ/μ` a border strip). The case
`r = 0` holds with `p_0 = 1` and the empty border strip of height `0`. -/
@[enumerative_combinatorics "thm_7_17_1"]
theorem schurFun_mul_psumFun {m : ℕ} (μ : m.Partition) (r : ℕ) :
    schurFun R (youngDiagramOf μ) * psumFun R r =
      ∑ lam : (m + r).Partition,
        (if IsBorderStrip (youngDiagramOf lam) (youngDiagramOf μ) then
          (-1 : R) ^ cellsHeight ((youngDiagramOf lam).cells \ (youngDiagramOf μ).cells)
        else 0) • schurFun R (youngDiagramOf lam) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [psumFun_zero, mul_one]
    refine ((Fintype.sum_eq_single μ fun lam hne => ?_).trans ?_).symm
    · rw [if_neg fun h => hne (eq_of_youngDiagramOf_le h.1).symm, zero_smul]
    · rw [if_pos ⟨le_rfl, fun c hc => by simp at hc, fun i j h => by simp at h⟩]
      simp [cellsHeight]
  refine eq_of_restrictVars_eq (m + r) fun n hn => ?_
  rw [map_mul, ← coe_schurPoly, restrictVars_psumFun_eq_sum_X_pow R hr, ← MvPolynomial.coe_mul,
    schurPoly_mul_sum_X_pow R μ hr hn, map_sum]
  simp only [map_smul, ← coe_schurPoly]
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_smul]

end EnumerativeCombinatorics
