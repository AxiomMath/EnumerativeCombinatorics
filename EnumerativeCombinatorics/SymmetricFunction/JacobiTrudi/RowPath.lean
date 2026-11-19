/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.LatticePath.CrossingPaths

/-!
# The lattice path of a row of a tableau

In the First Proof of the Jacobi-Trudi identity (Theorem 7.16.1 of Stanley, *Enumerative
Combinatorics* Vol. 2, pp. 342-343) a row of a skew tableau is read as a lattice path in `ℕ²` with
steps `(1, 0)` and `(0, -1)`. Here the row consists of the cells `lo ≤ c < hi`, with entries
`f c ≤ γ` weakly increasing in `c`, and its path starts at `(b, γ)`: the horizontal step of the
cell `c` is the step number `c - lo + f c`, at height `γ - f c`, and the path ends at
`(b + hi - lo, 0)` after `hi - lo + γ` steps. Its vertex number `r` is
`(b + N(r), γ + N(r) - r)`, where `N(r)` (`horizontalStepCount`) is the number of cells whose
horizontal step comes before step `r`.

## Main definitions

* `EnumerativeCombinatorics.rowCount`: the count `N(r)`.
* `EnumerativeCombinatorics.rowPath`: the path of a row.
* `EnumerativeCombinatorics.pathEntry`: the entries of the row read off a path.

## Main results

* `EnumerativeCombinatorics.isRightDownPath_rowPath`: it is a right-down path in `ℕ²`.
* `EnumerativeCombinatorics.pathWeight_rowPath`: its weight is `∏_c x_{γ - f c}`.
* `EnumerativeCombinatorics.eqOn_of_rowPath_eq`: a row is determined by its path.
* `EnumerativeCombinatorics.exists_rowPath_eq`: every right-down path from `(b, γ)` to
  `(b + hi - lo, 0)` is the path of a row.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section Row

variable (lo hi b γ : ℕ) (f : ℕ → ℕ)

/-- The number of cells `lo ≤ c < hi` of a row with entries `f` whose horizontal step
`c - lo + f c` comes before the step number `r`. -/
def horizontalStepCount (r : ℕ) : ℕ :=
  #{c ∈ Ico lo hi | c - lo + f c < r}

/-- The lattice path of the row `lo ≤ c < hi` with entries `f`, starting at `(b, γ)`: its vertex
number `r` is `(b + N(r), γ + N(r) - r)`, `N = horizontalStepCount lo hi f`. -/
def rowPath : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ :=
  ⟨hi - lo + γ, fun r =>
    ![(b : ℤ) + horizontalStepCount lo hi f r, (γ : ℤ) + horizontalStepCount lo hi f r - r]⟩

variable {lo hi b γ f}

/-- The positions of the horizontal steps of the cells of a weakly increasing row are strictly
increasing. -/
theorem rowPos_lt (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') {c c' : ℕ}
    (hc : lo ≤ c) (hcc' : c < c') (hc' : c' < hi) : c - lo + f c < c' - lo + f c' := by
  have := hf c c' hc hcc'.le hc'
  omega

/-- The horizontal steps of the cells of a weakly increasing row are at distinct positions. -/
theorem injOn_rowPos (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') :
    Set.InjOn (fun c => c - lo + f c) (Set.Ico lo hi) := by
  intro c hc c' hc' h
  simp only [Set.mem_Ico] at hc hc'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · have := rowPos_lt hf hc.1 h' hc'.2
    simp only at h
    omega
  · have := rowPos_lt hf hc'.1 h' hc.2
    simp only at h
    omega

/-- No cell has its horizontal step before step `0`. -/
@[simp]
theorem horizontalStepCount_zero : horizontalStepCount lo hi f 0 = 0 := by
  simp [horizontalStepCount]

/-- The count `N(r)` is monotone in `r`. -/
theorem horizontalStepCount_mono {r r' : ℕ} (h : r ≤ r') :
    horizontalStepCount lo hi f r ≤ horizontalStepCount lo hi f r' := by
  refine card_le_card fun c => ?_
  simp only [mem_filter]
  exact fun hc => ⟨hc.1, by omega⟩

/-- At most one cell has its horizontal step at a given position. -/
theorem card_rowPos_eq_le_one (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') (r : ℕ) :
    #{c ∈ Ico lo hi | c - lo + f c = r} ≤ 1 := by
  refine card_le_one.mpr fun c hc c' hc' => ?_
  simp only [mem_filter, mem_Ico] at hc hc'
  exact injOn_rowPos hf hc.1 hc'.1 (hc.2.trans hc'.2.symm)

/-- `N(r + 1)` is `N(r)` plus the number of cells whose horizontal step is step `r`. -/
theorem horizontalStepCount_succ (r : ℕ) :
    horizontalStepCount lo hi f (r + 1) =
      horizontalStepCount lo hi f r + #{c ∈ Ico lo hi | c - lo + f c = r} := by
  unfold horizontalStepCount
  rw [← card_union_of_disjoint, ← filter_or]
  · congr 1
    exact filter_congr fun c _ => by omega
  · exact disjoint_filter.mpr fun c _ h h' => by omega

/-- For a weakly increasing row, `N(r + 1) ≤ N(r) + 1`. -/
theorem horizontalStepCount_succ_le (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') (r : ℕ) :
    horizontalStepCount lo hi f (r + 1) ≤ horizontalStepCount lo hi f r + 1 := by
  rw [horizontalStepCount_succ]
  have := card_rowPos_eq_le_one hf r
  omega

/-- For a weakly increasing row, `N(r + d) ≤ N(r) + d`. -/
theorem horizontalStepCount_add_le (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') (r d : ℕ) :
    horizontalStepCount lo hi f (r + d) ≤ horizontalStepCount lo hi f r + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := horizontalStepCount_succ_le hf (r + d)
    rw [← add_assoc]
    omega

/-- The count `N(r)` is at most `r`. -/
theorem horizontalStepCount_le_self (r : ℕ) : horizontalStepCount lo hi f r ≤ r := by
  calc horizontalStepCount lo hi f r ≤ #(Ico lo (lo + r)) := by
        refine card_le_card fun c => ?_
        simp only [mem_filter, mem_Ico]
        omega
    _ = r := by simp

/-- For a row with entries `≤ γ`, every cell has its horizontal step before step `r` once
`hi - lo + γ ≤ r`. -/
theorem horizontalStepCount_of_le (hγ : ∀ c, lo ≤ c → c < hi → f c ≤ γ) {r : ℕ}
    (hr : hi - lo + γ ≤ r) :
    horizontalStepCount lo hi f r = hi - lo := by
  unfold horizontalStepCount
  rw [filter_true_of_mem fun c hc => ?_, Nat.card_Ico]
  simp only [mem_Ico] at hc
  have := hγ c hc.1 hc.2
  omega

/-- The cell `c` is among the first `N(r)` cells exactly when its horizontal step comes before
step `r`. -/
theorem lt_horizontalStepCount_iff (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') {c : ℕ}
    (hc : lo ≤ c) (hc' : c < hi) (r : ℕ) :
    c - lo < horizontalStepCount lo hi f r ↔ c - lo + f c < r := by
  constructor
  · intro h
    by_contra h'
    have : horizontalStepCount lo hi f r ≤ #(Ico lo c) := by
      refine card_le_card fun c' => ?_
      simp only [mem_filter, mem_Ico]
      rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      by_contra h4
      rcases (not_lt.mp h4).lt_or_eq with h5 | rfl
      · have := rowPos_lt hf hc h5 h2
        omega
      · omega
    simp only [Nat.card_Ico] at this
    omega
  · intro h
    have : #(Ico lo (c + 1)) ≤ horizontalStepCount lo hi f r := by
      refine card_le_card fun c' => ?_
      simp only [mem_filter, mem_Ico]
      rintro ⟨h1, h2⟩
      refine ⟨⟨h1, by omega⟩, ?_⟩
      rcases (Nat.lt_succ_iff.mp h2).lt_or_eq with h5 | rfl
      · have := rowPos_lt hf h1 h5 hc'
        omega
      · exact h
    simp only [Nat.card_Ico] at this
    omega

/-- At the horizontal step of the cell `c`, exactly the `c - lo` earlier cells have been
passed. -/
theorem horizontalStepCount_rowPos (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') {c : ℕ}
    (hc : lo ≤ c) (hc' : c < hi) : horizontalStepCount lo hi f (c - lo + f c) = c - lo := by
  have h1 := (lt_horizontalStepCount_iff hf hc hc' (c - lo + f c)).not.mpr (lt_irrefl _)
  rcases Nat.eq_zero_or_pos (c - lo) with h | h
  · omega
  · have h2 := (lt_horizontalStepCount_iff hf (c := c - 1) (by omega) (by omega) (c - lo + f c)).mpr
      (by have := rowPos_lt hf (c := c - 1) (c' := c) (by omega) (by omega) hc'; omega)
    omega

/-- The path of a row has `hi - lo + γ` steps. -/
theorem rowPath_fst : (rowPath lo hi b γ f).1 = hi - lo + γ := rfl

/-- The vertex number `r` of the path of a row is `(b + N(r), γ + N(r) - r)`. -/
theorem rowPath_snd (r : Fin ((rowPath lo hi b γ f).1 + 1)) :
    (rowPath lo hi b γ f).2 r =
      ![(b : ℤ) + horizontalStepCount lo hi f r, (γ : ℤ) + horizontalStepCount lo hi f r - r] := rfl

/-- For `r ≤ hi - lo + γ`, the clamped vertex number `r` of the path of a row is
`(b + N(r), γ + N(r) - r)`. -/
theorem pathVertexClamp_rowPath {r : ℕ} (hr : r ≤ hi - lo + γ) :
    pathVertexClamp (rowPath lo hi b γ f) r =
      ![(b : ℤ) + horizontalStepCount lo hi f r, (γ : ℤ) + horizontalStepCount lo hi f r - r] :=
  pathVertexClamp_of_le hr

/-- The path of a row starts at `(b, γ)`. -/
theorem rowPath_snd_zero : (rowPath lo hi b γ f).2 0 = ![(b : ℤ), γ] := by
  simp [rowPath_snd]

/-- The path of a row with entries `≤ γ` ends at `(b + (hi - lo), 0)`. -/
theorem rowPath_snd_last (hγ : ∀ c, lo ≤ c → c < hi → f c ≤ γ) :
    (rowPath lo hi b γ f).2 (Fin.last _) = ![((b + (hi - lo) : ℕ) : ℤ), 0] := by
  rw [rowPath_snd]
  simp only [Fin.val_last, rowPath_fst, horizontalStepCount_of_le hγ le_rfl]
  push_cast
  ring_nf

/-- The path of a row is a lattice path in `ℕ²` with steps `(1, 0)` and `(0, -1)`. -/
theorem isRightDownPath_rowPath (hγ : ∀ c, lo ≤ c → c < hi → f c ≤ γ)
    (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') :
    IsRightDownPath (rowPath lo hi b γ f) := by
  refine ⟨fun r => ?_, fun r j => ?_⟩
  · simp only [rowPath_snd, Fin.val_succ, Fin.val_castSucc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    have h1 := horizontalStepCount_succ_le hf r
    have h2 := horizontalStepCount_mono (lo := lo) (hi := hi) (f := f) (by omega : (r : ℕ) ≤ r + 1)
    rcases Nat.lt_or_ge (horizontalStepCount lo hi f r) (horizontalStepCount lo hi f (r + 1))
      with h | h
    · left
      have : horizontalStepCount lo hi f (r + 1) = horizontalStepCount lo hi f r + 1 := by omega
      ext j
      fin_cases j <;> simp [this]
      ring
    · right
      have : horizontalStepCount lo hi f (r + 1) = horizontalStepCount lo hi f r := by omega
      ext j
      fin_cases j <;> simp [this]
  · rw [rowPath_snd]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      positivity
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hr := r.is_le
      simp only [rowPath_fst] at hr
      have h1 := horizontalStepCount_add_le hf r (hi - lo + γ - r)
      rw [Nat.add_sub_cancel' hr, horizontalStepCount_of_le hγ le_rfl] at h1
      omega

/-- The step number `r` of the path of a row is horizontal exactly when it is the horizontal
step of a cell. -/
theorem pathStepWeight_rowPath (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') {r : ℕ}
    (hr : r < hi - lo + γ) :
    pathStepWeight (rowPath lo hi b γ f) r =
      if r ∈ (Ico lo hi).image (fun c => c - lo + f c) then
        MvPolynomial.X ((γ : ℤ) + horizontalStepCount lo hi f r - r).toNat
      else 1 := by
  rw [pathStepWeight, pathVertexClamp_rowPath hr.le, pathVertexClamp_rowPath (by omega)]
  have hsucc := horizontalStepCount_succ (lo := lo) (hi := hi) (f := f) r
  have hle := card_rowPos_eq_le_one hf r
  have hmem : r ∈ (Ico lo hi).image (fun c => c - lo + f c) ↔
      #{c ∈ Ico lo hi | c - lo + f c = r} = 1 := by
    rw [mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact le_antisymm hle (card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, rfl⟩⟩)
    · intro h
      obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < #{c ∈ Ico lo hi | c - lo + f c = r})
      exact ⟨c, (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩
  have heq : (![(b : ℤ) + ↑(horizontalStepCount lo hi f (r + 1)),
      ↑γ + ↑(horizontalStepCount lo hi f (r + 1)) - ↑(r + 1)] -
      ![(b : ℤ) + ↑(horizontalStepCount lo hi f r),
      ↑γ + ↑(horizontalStepCount lo hi f r) - ↑r] = ![1, 0]) ↔
      #{c ∈ Ico lo hi | c - lo + f c = r} = 1 := by
    constructor
    · intro h
      have := congrFun h 0
      simp only [Pi.sub_apply, Matrix.cons_val_zero] at this
      omega
    · intro h
      ext j
      fin_cases j <;> simp [hsucc, h]
      ring
  simp only [heq, hmem, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The weight of the path of a row is `∏_c x_{γ - f c}`, over its cells `c`. -/
theorem pathWeight_rowPath (hγ : ∀ c, lo ≤ c → c < hi → f c ≤ γ)
    (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') :
    pathWeight (rowPath lo hi b γ f) = ∏ c ∈ Ico lo hi, MvPolynomial.X (γ - f c) := by
  classical
  rw [pathWeight_eq_prod_range_pathStepWeight, rowPath_fst,
    prod_congr rfl fun r hr => pathStepWeight_rowPath hf (mem_range.mp hr), prod_ite_mem,
    inter_eq_right.mpr, prod_image]
  · refine prod_congr rfl fun c hc => ?_
    simp only [mem_Ico] at hc
    rw [horizontalStepCount_rowPos hf hc.1 hc.2]
    congr 1
    have := hγ c hc.1 hc.2
    omega
  · rw [coe_Ico]
    exact injOn_rowPos hf
  · intro r hr
    simp only [mem_image, mem_Ico] at hr
    obtain ⟨c, hc, rfl⟩ := hr
    have := hγ c hc.1 hc.2
    simp only [mem_range]
    omega

/-- A row is determined by its path: two weakly increasing rows with the same cells and the same
path agree on every cell. -/
theorem eqOn_of_rowPath_eq {f' : ℕ → ℕ} (hγ : ∀ c, lo ≤ c → c < hi → f c ≤ γ)
    (hf : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c')
    (hγ' : ∀ c, lo ≤ c → c < hi → f' c ≤ γ)
    (hf' : ∀ c c', lo ≤ c → c ≤ c' → c' < hi → f' c ≤ f' c')
    (h : rowPath lo hi b γ f = rowPath lo hi b γ f') {c : ℕ} (hc : lo ≤ c) (hc' : c < hi) :
    f c = f' c := by
  have hcount : ∀ r ≤ hi - lo + γ,
      horizontalStepCount lo hi f r = horizontalStepCount lo hi f' r := by
    intro r hr
    have := congrFun (congrArg (fun p => pathVertexClamp p r) h) 0
    simp only [pathVertexClamp_rowPath hr, Matrix.cons_val_zero] at this
    omega
  have key : ∀ r ≤ hi - lo + γ, (c - lo + f c < r ↔ c - lo + f' c < r) := fun r hr => by
    rw [← lt_horizontalStepCount_iff hf hc hc', ← lt_horizontalStepCount_iff hf' hc hc',
      hcount r hr]
  have h1 := hγ c hc hc'
  have h2 := hγ' c hc hc'
  have k1 := (key (c - lo + f c + 1) (by omega)).mp (by omega)
  have k2 := (key (c - lo + f' c + 1) (by omega)).mpr (by omega)
  omega

end Row

/-! ### Every right-down path is the path of a row -/

section Extract

/-- The number of steps of a path `p` after which its abscissa is still at most `X`: when `X`
is an abscissa of a horizontal step of a right-down path, this is the number of that step. -/
def pathPos (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (X : ℤ) : ℕ :=
  #{r ∈ range p.1 | pathVertexClamp p (r + 1) 0 ≤ X}

/-- Clamping the vertex index at the length of the path does not change the clamped vertex. -/
theorem pathVertexClamp_min (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (r : ℕ) :
    pathVertexClamp p (min r p.1) = pathVertexClamp p r := by
  simp [pathVertexClamp]

variable {p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}

/-- The abscissa of the clamped vertices of a right-down path is monotone. -/
theorem monotone_clamp_of_isRightDownPath (hp : IsRightDownPath p) :
    Monotone fun r => pathVertexClamp p r 0 :=
  monotone_nat_of_le_succ fun r => (clamp_step_of_isRightDownPath hp r).1

/-- The step number `pathPos p X` is the last one from an abscissa `≤ X`. -/
theorem pathPos_lt_iff (hp : IsRightDownPath p) {X : ℤ} (hX : p.2 0 0 ≤ X) {r : ℕ}
    (hr : r ≤ p.1) : pathPos p X < r ↔ X < pathVertexClamp p r 0 := by
  have hmono := monotone_clamp_of_isRightDownPath hp
  constructor
  · intro h
    by_contra hx
    push Not at hx
    have : #(range r) ≤ pathPos p X := by
      refine card_le_card fun r' hr' => ?_
      simp only [mem_range] at hr'
      simp only [mem_filter, mem_range]
      exact ⟨by omega, (hmono (by omega : r' + 1 ≤ r)).trans hx⟩
    simp only [card_range] at this
    omega
  · intro hx
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [pathVertexClamp_of_le (Nat.zero_le _)] at hx
      exact absurd hX (not_le.mpr hx)
    have : pathPos p X ≤ #(range (r - 1)) := by
      refine card_le_card fun r' hr' => ?_
      simp only [mem_filter, mem_range] at hr'
      simp only [mem_range]
      by_contra h
      have := hmono (by omega : r ≤ r' + 1)
      simp only at this
      omega
    simp only [card_range] at this
    omega

variable {lo hi b γ : ℕ}

/-- The entries of the row read off a right-down path: the cell `c` has entry
`pathPos p (b + (c - lo)) - (c - lo)`. -/
def pathEntry (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (lo b : ℕ) (c : ℕ) : ℕ :=
  pathPos p ((b + (c - lo) : ℕ) : ℤ) - (c - lo)

/-- The vertex number `r` of a right-down path from `(b, γ)` lies on the antidiagonal
`x - y = b - γ + r`. -/
theorem pathVertexClamp_sub_of_start (hp : IsRightDownPath p) (h0 : p.2 0 = ![(b : ℤ), γ])
    {r : ℕ} (hr : r ≤ p.1) : pathVertexClamp p r 0 - pathVertexClamp p r 1 = b - γ + r := by
  have h00 : p.2 0 0 = b := by rw [h0]; rfl
  have h01 : p.2 0 1 = γ := by rw [h0]; rfl
  rw [(clamp_sub_of_isRightDownPath hp hr).1, h00, h01]

/-- A right-down path from `(b, γ)` to `(b + (hi - lo), 0)` has `hi - lo + γ` steps. -/
theorem fst_eq_of_isRightDownPath (hp : IsRightDownPath p) (h0 : p.2 0 = ![(b : ℤ), γ])
    (hl : p.2 (Fin.last p.1) = ![((b + (hi - lo) : ℕ) : ℤ), 0]) : p.1 = hi - lo + γ := by
  have hk := length_eq_of_isRightDownPath hp h0 hl
  push_cast at hk
  omega

/-- For a right-down path from `(b, γ)`, the step number `pathPos p (b + d)` is the last one from
an abscissa `≤ b + d`. -/
theorem pathPos_lt_iff_of_start (hp : IsRightDownPath p) (h0 : p.2 0 = ![(b : ℤ), γ]) (d : ℕ)
    {r : ℕ} (hr : r ≤ p.1) :
    pathPos p ((b + d : ℕ) : ℤ) < r ↔ ((b + d : ℕ) : ℤ) < pathVertexClamp p r 0 := by
  have h00 : p.2 0 0 = b := by rw [h0]; rfl
  exact pathPos_lt_iff hp (by rw [h00]; push_cast; omega) hr

/-- A right-down path from `(b, γ)` takes at least `d` steps to pass the abscissa `b + d`. -/
theorem le_pathPos_of_isRightDownPath (hp : IsRightDownPath p) (h0 : p.2 0 = ![(b : ℤ), γ])
    {d : ℕ} (hd : d ≤ p.1) : d ≤ pathPos p ((b + d : ℕ) : ℤ) := by
  have h01 : p.2 0 1 = γ := by rw [h0]; rfl
  have : #(range d) ≤ pathPos p ((b + d : ℕ) : ℤ) := by
    refine card_le_card fun r' hr' => ?_
    simp only [mem_range] at hr'
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    have h1 := pathVertexClamp_sub_of_start hp h0 (r := r' + 1) (by omega)
    have h2 := (clamp_sub_of_isRightDownPath hp (r := r' + 1) (by omega)).2
    push_cast at h1 ⊢
    omega
  simpa using this

/-- A right-down path from `(b, γ)` passes the abscissa `b + d` within `d + γ` steps. -/
theorem pathPos_le_of_isRightDownPath (hp : IsRightDownPath p) (h0 : p.2 0 = ![(b : ℤ), γ])
    {d : ℕ} (hd : d + γ < p.1) : pathPos p ((b + d : ℕ) : ℤ) ≤ d + γ := by
  have h := (pathPos_lt_iff_of_start hp h0 d (r := d + γ + 1) (by omega)).mpr (by
    have h1 := pathVertexClamp_sub_of_start hp h0 (r := d + γ + 1) (by omega)
    have h2 := clamp_nonneg_of_isRightDownPath hp (d + γ + 1) 1
    push_cast at h1 ⊢
    omega)
  omega

/-- A right-down path from `(b, γ)` passes the abscissa `b + d + 1` strictly after `b + d`. -/
theorem pathPos_lt_pathPos_succ (hp : IsRightDownPath p) (h0 : p.2 0 = ![(b : ℤ), γ])
    {d : ℕ} (hd : d + γ < p.1) :
    pathPos p ((b + d : ℕ) : ℤ) + 1 ≤ pathPos p ((b + (d + 1) : ℕ) : ℤ) := by
  set P := pathPos p ((b + d : ℕ) : ℤ)
  have hPk : P + 1 ≤ p.1 := by have := pathPos_le_of_isRightDownPath hp h0 hd; omega
  have h1 := (pathPos_lt_iff_of_start hp h0 d hPk).mp (by omega)
  have h2 := (pathPos_lt_iff_of_start hp h0 d (r := P) (by omega)).not.mp (lt_irrefl _)
  have h3 := (clamp_step_of_isRightDownPath hp P).2
  have h4 := (pathPos_lt_iff_of_start hp h0 (d + 1) hPk).not.mpr (by push_cast at h1 h2 ⊢; omega)
  omega

/-- The count `N(r)` of the row read off a right-down path from `(b, γ)` to `(b + (hi - lo), 0)`
is the abscissa of its vertex number `r`, shifted by `b`. -/
theorem horizontalStepCount_pathEntry (hp : IsRightDownPath p) (h0 : p.2 0 = ![(b : ℤ), γ])
    (hl : p.2 (Fin.last p.1) = ![((b + (hi - lo) : ℕ) : ℤ), 0]) {r : ℕ} (hr : r ≤ p.1) :
    (horizontalStepCount lo hi (pathEntry p lo b) r : ℤ) = pathVertexClamp p r 0 - b := by
  have hk' := fst_eq_of_isRightDownPath hp h0 hl
  have hmono := monotone_clamp_of_isRightDownPath hp
  have hxr0 : (b : ℤ) ≤ pathVertexClamp p r 0 := by
    have hx0 : pathVertexClamp p 0 0 = b := by
      rw [pathVertexClamp_of_le (Nat.zero_le _)]
      exact show p.2 0 0 = b by rw [h0]; rfl
    rw [← hx0]
    exact hmono (Nat.zero_le r)
  have hxl : pathVertexClamp p r 0 ≤ ((b + (hi - lo) : ℕ) : ℤ) := by
    have h := hmono (Nat.le_add_right r p.1)
    simp only at h
    rwa [pathVertexClamp_of_length_le (Nat.le_add_left _ _), hl] at h
  have hset : {c ∈ Ico lo hi | c - lo + pathEntry p lo b c < r} =
      Ico lo (lo + (pathVertexClamp p r 0 - b).toNat) := by
    ext c
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨hc, hc'⟩, h⟩
      have h1 := le_pathPos_of_isRightDownPath hp h0 (d := c - lo) (by omega)
      have h2 := (pathPos_lt_iff_of_start hp h0 (c - lo) hr).mp (by unfold pathEntry at h; omega)
      push_cast at h2
      omega
    · rintro ⟨hc, hc'⟩
      have hc'' : c < hi := by omega
      refine ⟨⟨hc, hc''⟩, ?_⟩
      have h1 := le_pathPos_of_isRightDownPath hp h0 (d := c - lo) (by omega)
      have h2 := (pathPos_lt_iff_of_start hp h0 (c - lo) hr).mpr (by push_cast; omega)
      unfold pathEntry
      omega
  rw [horizontalStepCount, hset, Nat.card_Ico]
  omega

/-- Every right-down path from `(b, γ)` to `(b + hi - lo, 0)` is the path of a weakly increasing
row with cells `lo ≤ c < hi` and entries `≤ γ`. -/
theorem exists_rowPath_eq (hp : IsRightDownPath p) (h0 : p.2 0 = ![(b : ℤ), γ])
    (hl : p.2 (Fin.last p.1) = ![((b + (hi - lo) : ℕ) : ℤ), 0]) :
    ∃ f : ℕ → ℕ, (∀ c, lo ≤ c → c < hi → f c ≤ γ) ∧
      (∀ c c', lo ≤ c → c ≤ c' → c' < hi → f c ≤ f c') ∧ rowPath lo hi b γ f = p := by
  have hk' := fst_eq_of_isRightDownPath hp h0 hl
  refine ⟨pathEntry p lo b, fun c hc hc' => ?_, fun c c' hc hcc' hc' => ?_, ?_⟩
  · have := pathPos_le_of_isRightDownPath hp h0 (d := c - lo) (by omega)
    unfold pathEntry
    omega
  · induction c', hcc' using Nat.le_induction with
    | base => exact le_rfl
    | succ c' hcc' ih =>
      refine (ih (by omega)).trans ?_
      have h1 := pathPos_lt_pathPos_succ hp h0 (d := c' - lo) (by omega)
      have h2 := le_pathPos_of_isRightDownPath hp h0 (d := c' - lo) (by omega)
      unfold pathEntry
      rw [show c' + 1 - lo = c' - lo + 1 by omega]
      omega
  · refine sigma_eq_of_pathVertexClamp_eq (by rw [rowPath_fst, hk']) fun r => ?_
    rw [← pathVertexClamp_min, ← pathVertexClamp_min p r, rowPath_fst, ← hk',
      pathVertexClamp_rowPath (by omega)]
    have h1 := horizontalStepCount_pathEntry hp h0 hl (min_le_right r p.1)
    have h2 := pathVertexClamp_sub_of_start hp h0 (min_le_right r p.1)
    funext j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      omega
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega

end Extract

end EnumerativeCombinatorics
