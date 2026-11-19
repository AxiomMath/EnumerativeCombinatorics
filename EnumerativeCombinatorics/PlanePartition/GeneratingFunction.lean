/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.PlanePartition.Basic
public import EnumerativeCombinatorics.SymmetricFunction.SumSchurFun
public import EnumerativeCombinatorics.YoungTableau.RSK.Symmetry
public import EnumerativeCombinatorics.PlanePartition.RowColumnBound
public import EnumerativeCombinatorics.PlanePartition.Symmetric

/-!
# Plane partitions and the RSK algorithm (Section 7.20)

Section 7.20 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 365-371:

* Theorem 7.13.1 and Corollary 7.13.6 for the reverse RSK algorithm `RSK′` (pp. 368, 370);
* Theorem 7.20.1: `∑_{π ∈ 𝒫(r, c)} q^{tr(π)} x^{|π|} = ∏_{i ≤ r, j ≤ c} (1 - q x^{i+j-1})⁻¹`;
* Corollary 7.20.2 ((7.100)) and Corollary 7.20.3 (MacMahon): the generating functions of plane
  partitions with at most `r` rows and of all plane partitions;
* Theorem 7.20.4 and Corollary 7.20.5: the same for symmetric plane partitions.

## Implementation notes

The two-variable series live in `MvPowerSeries (Fin 2) ℚ` with `q = X 0` and `x = X 1`; sums over
infinite sets of plane partitions are `HasSum` in the coefficientwise (Pi) topology. Products are
indexed from `0`, so the book's factor `(i, j)` is the factor `(i - 1, j - 1)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

noncomputable section

/-! ### Complementing the entries of a row insertion -/

section Complement

variable {lt lt' : ℕ → ℕ → Bool} {c : ℕ}

/-- The entries of the row returned by `rowBumpBy` come from the row or are the inserted entry,
and the bumped entry comes from the row. -/
private lemma mem_rowBumpBy (row : List ℕ) (k : ℕ) :
    (∀ x ∈ (rowBumpBy lt row k).1, x ∈ row ∨ x = k) ∧
      ∀ b, (rowBumpBy lt row k).2 = some b → b ∈ row :=
  ⟨fun _ hx => (mem_of_mem_rowBumpBy_fst hx).symm, fun _ hb => mem_of_rowBumpBy_snd hb⟩

/-- Complementing the entries `e ↦ c - 1 - e` of a row (all `< c`) and of the inserted entry turns
bumping by `lt` into bumping by `lt'`. -/
private lemma rowBumpBy_map_complement
    (hlt : ∀ k a, k < c → a < c → lt' (c - 1 - k) (c - 1 - a) = lt k a)
    (row : List ℕ) {k : ℕ} (hrow : ∀ x ∈ row, x < c) (hk : k < c) :
    rowBumpBy lt' (row.map (c - 1 - ·)) (c - 1 - k) =
      ((rowBumpBy lt row k).1.map (c - 1 - ·), (rowBumpBy lt row k).2.map (c - 1 - ·)) := by
  induction row with
  | nil => simp [rowBumpBy]
  | cons a r ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hrow
    simp only [List.map_cons, rowBumpBy, hlt k a hk hrow.1]
    split_ifs <;> simp [ih hrow.2]

/-- All entries of a tableau (given by its rows) are `< c`. -/
private def EntriesLT (c : ℕ) (P : List (List ℕ)) : Prop := ∀ row ∈ P, ∀ x ∈ row, x < c

private lemma entriesLT_rowInsertBy {P : List (List ℕ)} (hP : EntriesLT c P) {k : ℕ}
    (hk : k < c) : EntriesLT c (rowInsertBy lt P k) := by
  induction P generalizing k with
  | nil => simpa [EntriesLT, rowInsertBy] using hk
  | cons r rs ih =>
    have hr : ∀ x ∈ r, x < c := hP r (List.mem_cons_self ..)
    have hrs : EntriesLT c rs := fun row h => hP row (List.mem_cons_of_mem _ h)
    have h1 : ∀ x ∈ (rowBumpBy lt r k).1, x < c := fun x hx =>
      ((mem_rowBumpBy r k).1 x hx).elim (hr x) (· ▸ hk)
    unfold rowInsertBy
    rcases hb : rowBumpBy lt r k with ⟨r', _ | b⟩
    · rw [hb] at h1
      exact List.forall_mem_cons.2 ⟨h1, hrs⟩
    · rw [hb] at h1
      exact List.forall_mem_cons.2 ⟨h1, ih hrs (hr b ((mem_rowBumpBy r k).2 b (by rw [hb])))⟩

private lemma rowInsertBy_map_complement
    (hlt : ∀ k a, k < c → a < c → lt' (c - 1 - k) (c - 1 - a) = lt k a)
    {P : List (List ℕ)} (hP : EntriesLT c P) {k : ℕ} (hk : k < c) :
    rowInsertBy lt' (P.map (List.map (c - 1 - ·))) (c - 1 - k) =
      (rowInsertBy lt P k).map (List.map (c - 1 - ·)) := by
  induction P generalizing k with
  | nil => simp [rowInsertBy]
  | cons r rs ih =>
    have hr : ∀ x ∈ r, x < c := hP r (List.mem_cons_self ..)
    have hrs : EntriesLT c rs := fun row h => hP row (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, rowInsertBy, rowBumpBy_map_complement hlt r hr hk]
    rcases hb : rowBumpBy lt r k with ⟨r', _ | b⟩
    · simp
    · have hbr : b ∈ r := (mem_rowBumpBy r k).2 b (by rw [hb])
      simp [ih hrs (hr b hbr)]

private lemma insertionPathFromBy_map_complement
    (hlt : ∀ k a, k < c → a < c → lt' (c - 1 - k) (c - 1 - a) = lt k a)
    {P : List (List ℕ)} (hP : EntriesLT c P) {k : ℕ} (hk : k < c) (i : ℕ) :
    insertionPathFromBy lt' i (P.map (List.map (c - 1 - ·))) (c - 1 - k) =
      insertionPathFromBy lt i P k := by
  -- the length of the prefix kept by `rowBumpBy` is unchanged by complementing
  have hlen : ∀ (row : List ℕ) {k : ℕ}, (∀ x ∈ row, x < c) → k < c →
      ((row.map (c - 1 - ·)).takeWhile fun a => !lt' (c - 1 - k) a).length =
        (row.takeWhile fun a => !lt k a).length := by
    intro row k hrow hk
    induction row with
    | nil => simp
    | cons a r ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hrow
      simp only [List.map_cons, List.takeWhile_cons, hlt k a hk hrow.1]
      split_ifs <;> simp [ih hrow.2]
  induction P generalizing k i with
  | nil => simp [insertionPathFromBy]
  | cons r rs ih =>
    have hr : ∀ x ∈ r, x < c := hP r (List.mem_cons_self ..)
    have hrs : EntriesLT c rs := fun row h => hP row (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, insertionPathFromBy, rowBumpBy_map_complement hlt r hr hk,
      hlen r hr hk]
    rcases hb : rowBumpBy lt r k with ⟨r', _ | b⟩
    · simp
    · have hbr : b ∈ r := (mem_rowBumpBy r k).2 b (by rw [hb])
      simp [ih hrs (hr b hbr)]

/-- Complementing the bottom line `e ↦ c - 1 - e` of a two-line array (entries `< c`) and
relabelling its top line by any `g` turns RSK with comparison `lt` into RSK with comparison `lt'`,
with `P` complemented and `Q` relabelled by `g`. -/
private lemma rskListBy_map_complement
    (hlt : ∀ k a, k < c → a < c → lt' (c - 1 - k) (c - 1 - a) = lt k a) (g : ℕ → ℕ)
    (u : List (ℕ × ℕ)) (hu : ∀ p ∈ u, p.2 < c) :
    rskListBy lt' (u.map fun p => (g p.1, c - 1 - p.2)) =
      Prod.map (List.map (List.map (c - 1 - ·))) (List.map (List.map g)) (rskListBy lt u) := by
  suffices h : ∀ PQ : List (List ℕ) × List (List ℕ), EntriesLT c PQ.1 →
      (u.map fun p => (g p.1, c - 1 - p.2)).foldl (rskStepBy lt')
          (Prod.map (List.map (List.map (c - 1 - ·))) (List.map (List.map g)) PQ) =
        Prod.map (List.map (List.map (c - 1 - ·))) (List.map (List.map g))
          (u.foldl (rskStepBy lt) PQ) by
    simpa [rskListBy] using h ([], []) (by simp [EntriesLT])
  induction u with
  | nil => simp
  | cons p u ih =>
    intro PQ hPQ
    simp only [List.mem_cons, forall_eq_or_imp] at hu
    simp only [List.map_cons, List.foldl_cons]
    rw [← ih hu.2 _ (entriesLT_rowInsertBy hPQ hu.1)]
    congr 1
    simp only [rskStepBy, rowInsertBy_map_complement hlt hPQ hu.1,
      newCellBy, insertionPathBy, insertionPathFromBy_map_complement hlt hPQ hu.1,
      ← appendAtRow_map, Prod.map]

end Complement

/-! ### The two-line array of the complemented matrix -/

/-- If `A` is supported in `[0, r) × [0, c)`, the two-line array of
`Aᶜ (i, j) = A (r - 1 - i, c - 1 - j)` is that of `A`, complemented and read backwards. -/
private lemma twoLineArray_mapDomain_complement (A : ℕ × ℕ →₀ ℕ) {r c : ℕ}
    (hA : ∀ p ∈ A.support, p.1 < r ∧ p.2 < c) :
    twoLineArray (A.mapDomain fun p => (r - 1 - p.1, c - 1 - p.2)) =
      ((twoLineArray A).map fun p => (r - 1 - p.1, c - 1 - p.2)).reverse := by
  set ψ : ℕ × ℕ → ℕ × ℕ := fun p => (r - 1 - p.1, c - 1 - p.2)
  set M := ((twoLineArray A).map ψ).reverse
  have hsort : ((A.mapDomain ψ).toMultiset.map toLex).sort (· ≤ ·) = M.map toLex := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => le_antisymm h₁ h₂)
      (Multiset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_map, List.pairwise_reverse, List.pairwise_map]
      -- `ψ` reverses the lexicographic order on `[0, r) × [0, c)`
      refine (pairwise_twoLineArray A).imp_of_mem fun {a b} ha hb h => ?_
      have ha' := hA _ (mem_twoLineArray.1 ha)
      have hb' := hA _ (mem_twoLineArray.1 hb)
      change toLex (r - 1 - b.1, c - 1 - b.2) ≤ toLex (r - 1 - a.1, c - 1 - a.2)
      rw [Prod.Lex.toLex_le_toLex] at h ⊢
      omega
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Multiset.coe_reverse,
        ← Multiset.map_coe, coe_twoLineArray, ← Finsupp.toMultiset_map]
  rw [twoLineArray, hsort, List.map_map]
  exact List.map_id _

/-! ### `RSK′` as complemented RSK -/

/-- The complement-reversal reduction of `RSK′` to RSK (p. 368, the book's negation argument in
`ℕ`): if `A` is supported in `[0, r) × [0, c)` and `Aᶜ (i, j) = A (r - 1 - i, c - 1 - j)` (here
`A.mapDomain (i, j) ↦ (r - 1 - i, c - 1 - j)`), then `A →RSK′ (P, Q)` is `Aᶜ →RSK (P₀, Q₀)` with
every entry `e` of `P₀` replaced by `c - 1 - e` and every entry `e` of `Q₀` by `r - 1 - e`.
Indices and entries are `0`-based. -/
@[enumerative_combinatorics "lem_7_20_p368_rsk_reverse_complement"]
theorem rskReverse_eq_map_rsk_mapDomain (A : ℕ × ℕ →₀ ℕ) {r c : ℕ}
    (hA : ∀ p ∈ A.support, p.1 < r ∧ p.2 < c) :
    rskReverse A = Prod.map (List.map (List.map (c - 1 - ·))) (List.map (List.map (r - 1 - ·)))
      (rsk (A.mapDomain fun p => (r - 1 - p.1, c - 1 - p.2))) := by
  set ψ : ℕ × ℕ → ℕ × ℕ := fun p => (r - 1 - p.1, c - 1 - p.2)
  have hu : ∀ p ∈ twoLineArray (A.mapDomain ψ), p.2 < c := by
    intro p hp
    rw [twoLineArray_mapDomain_complement A hA, List.mem_reverse, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have := (hA q (mem_twoLineArray.1 hq)).2
    omega
  have hinv : (twoLineArray A).reverse =
      (twoLineArray (A.mapDomain ψ)).map fun p => (r - 1 - p.1, c - 1 - p.2) := by
    rw [twoLineArray_mapDomain_complement A hA, List.map_reverse, List.map_map]
    congr 1
    refine (List.map_congr_left fun q hq => ?_).trans (List.map_id _) |>.symm
    have := hA q (mem_twoLineArray.1 hq)
    simp only [Function.comp_apply, id_eq]
    ext <;> simp <;> omega
  rw [rskReverse, hinv]
  exact rskListBy_map_complement (fun k a _ _ => by
    simp only [rskRevLt, rskLt, decide_eq_decide]; omega) _ _ hu

/-! ### Theorem 7.13.1 and Corollary 7.13.6 for `RSK′` (p. 370) -/

/-- A side length `N` of a square `[0, N) × [0, N)` containing the support of `A`. -/
private lemma exists_square_bound (A : ℕ × ℕ →₀ ℕ) :
    ∃ N, ∀ p ∈ A.support, p.1 < N ∧ p.2 < N := by
  refine ⟨A.support.sup (fun p => max p.1 p.2) + 1, fun p hp => ?_⟩
  have : max p.1 p.2 ≤ A.support.sup (fun p => max p.1 p.2) :=
    Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
  omega

/-- Complementing in a square commutes with transposing. -/
private lemma transposeMat_mapDomain_complement (A : ℕ × ℕ →₀ ℕ) (N : ℕ) :
    transposeMat (A.mapDomain fun p => (N - 1 - p.1, N - 1 - p.2)) =
      (transposeMat A).mapDomain fun p => (N - 1 - p.1, N - 1 - p.2) := by
  simp only [transposeMat, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  rfl

/-- Theorem 7.13.1 for `RSK′` (p. 370, "Theorem 7.13.1 holds equally well for RSK′"): if
`A →RSK′ (P, Q)` then `Aᵗ →RSK′ (Q, P)`. -/
@[enumerative_combinatorics "lem_7_20_p370_rsk_reverse_transpose"]
theorem rskReverse_transposeMat (A : ℕ × ℕ →₀ ℕ) :
    rskReverse (transposeMat A) = (rskReverse A).swap := by
  obtain ⟨N, hN⟩ := exists_square_bound A
  have hNt : ∀ p ∈ (transposeMat A).support, p.1 < N ∧ p.2 < N := fun p hp =>
    (hN _ ((mem_support_transposeMat_iff _ _).1 hp)).symm
  rw [rskReverse_eq_map_rsk_mapDomain _ hNt, rskReverse_eq_map_rsk_mapDomain _ hN,
    ← transposeMat_mapDomain_complement, rsk_transposeMat]
  rfl

/-- Corollary 7.13.6 for `RSK′` (p. 370): if `A →RSK′ (P, Q)`, then `A = Aᵗ` if and only if
`P = Q`; so `A →RSK′ (P, P)` for some `P` if and only if `A` is symmetric. -/
@[enumerative_combinatorics "lem_7_20_p370_rsk_reverse_symm_iff"]
theorem transposeMat_eq_self_iff_rskReverse_fst_eq_snd (A : ℕ × ℕ →₀ ℕ) :
    transposeMat A = A ↔ (rskReverse A).1 = (rskReverse A).2 := by
  obtain ⟨N, hN⟩ := exists_square_bound A
  set Ac := A.mapDomain fun p => (N - 1 - p.1, N - 1 - p.2)
  -- complementing twice in the square `[0, N) × [0, N)` gives back `A`
  have hcc : Ac.mapDomain (fun p => (N - 1 - p.1, N - 1 - p.2)) = A := by
    rw [← Finsupp.mapDomain_comp]
    refine (Finsupp.mapDomain_congr fun p hp => ?_).trans (Finsupp.mapDomain_id)
    have := hN p hp
    ext <;> simp <;> omega
  -- RSK of the complemented matrix is `RSK′` of the matrix, complemented
  have hrsk : rsk Ac = Prod.map (List.map (List.map (N - 1 - ·)))
      (List.map (List.map (N - 1 - ·))) (rskReverse A) := by
    rw [rsk, rskList, twoLineArray_mapDomain_complement A hN, ← List.map_reverse, rskReverse]
    exact rskListBy_map_complement (fun k a _ _ => by
      simp only [rskRevLt, rskLt, decide_eq_decide]; omega) _ _ fun p hp =>
      (hN p (mem_twoLineArray.1 (List.mem_reverse.1 hp))).2
  have hsymm : transposeMat A = A ↔ transposeMat Ac = Ac :=
    ⟨fun h => by rw [transposeMat_mapDomain_complement, h], fun h => by
      rw [← hcc, transposeMat_mapDomain_complement]
      exact congrArg (Finsupp.mapDomain _) h⟩
  rw [hsymm, transposeMat_eq_self_iff_rsk_fst_eq_snd]
  constructor
  · intro h
    rw [rskReverse_eq_map_rsk_mapDomain A hN]
    exact congrArg _ h
  · intro h
    rw [hrsk]
    exact congrArg _ h


/-! ### Theorem 7.20.1 and Corollaries 7.20.2, 7.20.3 (pp. 366, 369) -/

open MvPowerSeries MvPowerSeries.WithPiTopology in
/-- **Theorem 7.20.1** (p. 366). For `r, c ∈ ℙ`,
`∑_{π ∈ 𝒫(r, c)} q^{tr(π)} x^{|π|} = ∏_{i=1}^{r} ∏_{j=1}^{c} (1 - q x^{i+j-1})⁻¹`,
in `ℚ[[q, x]]` with `q = X 0` and `x = X 1`, the sum converging in the coefficientwise (Pi)
topology. The product indices are `0`-based: the book's factor `(i, j)` is the factor
`(i - 1, j - 1)` here, with exponent `(i - 1) + (j - 1) + 1 = i + j - 1`. -/
@[enumerative_combinatorics "thm_7_20_1"]
theorem hasSum_trace_size_planePartitionsRC (r c : ℕ) (hr : 1 ≤ r) (hc : 1 ≤ c) :
    HasSum (fun π : planePartitionsRC r c =>
        (X 0 ^ π.1.trace * X 1 ^ π.1.size : MvPowerSeries (Fin 2) ℚ))
      (∏ i ∈ range r, ∏ j ∈ range c, (1 - X 0 * X 1 ^ (i + j + 1))⁻¹) := by
  rw [← prod_range_inv_one_sub_X_mul_X_pow_reflect,
    ← (Equiv.ofBijective _ (matrixToPlanePartitionRC_bijective hr hc)).hasSum_iff]
  refine (hasSum_prod_pow_of_support_subset _ _).congr_fun fun A => ?_
  obtain ⟨-, htr, hsz⟩ :=
    RSKPiPrimeCorr.mem_and_trace_and_size A.2 (exists_rskPiPrimeCorr A.2).choose_spec
  simp only [Function.comp_apply, Equiv.ofBijective_apply, matrixToPlanePartitionRC]
  rw [htr, hsz, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm (A.1 p)]

/-! ### Congruences modulo `x ^ (n + 1)` -/

section Congruence

open PowerSeries

/-- The quotient map `ℚ[[x]] → ℚ[[x]] ⧸ (x^{n+1})`. -/
private abbrev mkModXPow (n : ℕ) :
    PowerSeries ℚ →+* PowerSeries ℚ ⧸ Ideal.span {(X : PowerSeries ℚ) ^ (n + 1)} :=
  Ideal.Quotient.mk _

/-- Series that agree modulo `x^{n+1}` have the same coefficient of `x^n`. -/
private theorem coeff_eq_of_mkModXPow_eq {n : ℕ} {A B : PowerSeries ℚ}
    (h : mkModXPow n A = mkModXPow n B) : coeff n A = coeff n B := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  exact sub_eq_zero.mp (by simpa using h n (Nat.lt_succ_self n))

/-- `(1 - x^{k+1})⁻¹ = 1 + x^{k+1} (1 - x^{k+1})⁻¹`. -/
private theorem inv_one_sub_X_pow_sub_one (k : ℕ) :
    (1 - X ^ (k + 1) : PowerSeries ℚ)⁻¹ - 1 = X ^ (k + 1) * (1 - X ^ (k + 1))⁻¹ := by
  have h := PowerSeries.mul_inv_cancel (1 - X ^ (k + 1) : PowerSeries ℚ) (by simp)
  linear_combination h

/-- `(1 - x^{k+1})⁻¹ ≡ 1` modulo `x^{n+1}` when `n ≤ k`. -/
private theorem mkModXPow_inv_one_sub_X_pow {n k : ℕ} (hk : n ≤ k) :
    mkModXPow n (1 - X ^ (k + 1) : PowerSeries ℚ)⁻¹ = 1 := by
  rw [← map_one (mkModXPow n), Ideal.Quotient.eq, Ideal.mem_span_singleton,
    inv_one_sub_X_pow_sub_one]
  exact (pow_dvd_pow X (by omega)).mul_right _

end Congruence

/-! ### The coefficient lemma -/

section Coefficient

open PowerSeries PowerSeries.WithPiTopology

/-- The family `i ↦ ((1 - x^{i+1})⁻¹)^{m i}` is multipliable for the coefficientwise topology. -/
private theorem multipliable_inv_one_sub_X_pow_pow (m : ℕ → ℕ) :
    Multipliable fun i : ℕ => ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ m i := by
  have hf : (fun i : ℕ => ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ m i) =
      fun i => 1 + (((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ m i - 1) := by
    simp
  rw [hf]
  refine multipliable_one_add_of_tendsto_order_atTop_nhds_top ℚ ?_
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  filter_upwards [Filter.eventually_ge_atTop n] with i hi
  have hdvd : X ^ (i + 1) ∣ ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ m i - 1 := by
    have h1 : X ^ (i + 1) ∣ (1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹ - 1 := by
      rw [inv_one_sub_X_pow_sub_one]
      exact dvd_mul_right _ _
    simpa using h1.trans (sub_dvd_pow_sub_pow _ 1 (m i))
  refine lt_of_lt_of_le ?_ (le_order _ (i + 1) fun j hj => ?_)
  · exact_mod_cast (by omega : n < i + 1)
  · exact X_pow_dvd_iff.mp hdvd j (by exact_mod_cast hj)

end Coefficient

open PowerSeries PowerSeries.WithPiTopology in
/-- The coefficient of `x^n` in `∏_{i ≥ 1} (1 - x^i)^{-m_i}` is that of the finite product
`∏_{i=1}^{n} (1 - x^i)^{-m_i}` (the limits of p. 369 in Corollaries 7.20.2 and 7.20.3). The index
is `0`-based: the factor `i` here is the book's factor `i + 1`, with exponent `m i`. The family is
multipliable for the Pi topology, so `∏'` is the genuine infinite product. -/
@[enumerative_combinatorics "lem_7_20_p369_coeff_tprod"]
theorem coeff_tprod_inv_one_sub_X_pow_pow (m : ℕ → ℕ) (n : ℕ) :
    coeff n (∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ m i) =
      coeff n (∏ i ∈ range n, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ m i) := by
  have ht := ((continuous_coeff ℚ n).tendsto _).comp
    (multipliable_inv_one_sub_X_pow_pow m).hasProd.tendsto_prod_nat
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop n] with N hN
  -- the factors with `i ≥ n` are `≡ 1` modulo `x^{n+1}`
  have h : mkModXPow n (∏ i ∈ Ico n N, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ m i) = 1 := by
    rw [map_prod]
    refine prod_eq_one fun i hi => ?_
    rw [map_pow, mkModXPow_inv_one_sub_X_pow (mem_Ico.mp hi).1, one_pow]
  refine (coeff_eq_of_mkModXPow_eq ?_).symm
  dsimp only
  rw [← prod_range_mul_prod_Ico _ hN, map_mul, h, mul_one]

/-! ### Size bounds for plane partitions -/

section Size

namespace PlanePartition

variable (π : PlanePartition)

/-- A set of cells of a plane partition has at most `|π|` elements, as each part is `≥ 1`. -/
theorem card_le_size_of_subset_support {s : Finset (ℕ × ℕ)} (hs : s ⊆ π.toFinsupp.support) :
    s.card ≤ π.size := by
  calc s.card ≤ π.toFinsupp.support.card := card_le_card hs
    _ = ∑ p ∈ π.toFinsupp.support, 1 := (card_eq_sum_ones _)
    _ ≤ ∑ p ∈ π.toFinsupp.support, π.toFinsupp p :=
        sum_le_sum fun p hp => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)

/-- `tr(π) ≤ |π|`. -/
theorem trace_le_size : π.trace ≤ π.size :=
  sum_le_sum fun p _ => by dsimp only; split_ifs <;> simp

/-- `ℓ₂(π) ≤ |π|`. -/
theorem numCols_le_size : π.numCols ≤ π.size := by
  have h : ((range π.numCols).image fun j => ((0 : ℕ), j)) ⊆ π.toFinsupp.support := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (mem_range.mp hj)
  have hinj : Function.Injective fun j : ℕ => ((0 : ℕ), j) := fun a b h => (Prod.mk.inj h).2
  simpa [card_image_of_injective _ hinj] using π.card_le_size_of_subset_support h

/-- `ℓ₁(π) ≤ |π|`. -/
theorem numRows_le_size : π.numRows ≤ π.size := by
  have h : ((range π.numRows).image fun i => (i, (0 : ℕ))) ⊆ π.toFinsupp.support := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact YoungDiagram.mem_iff_lt_colLen.mpr (mem_range.mp hi)
  have hinj : Function.Injective fun i : ℕ => (i, (0 : ℕ)) := fun a b h => (Prod.mk.inj h).1
  simpa [card_image_of_injective _ hinj] using π.card_le_size_of_subset_support h

end PlanePartition

end Size

/-! ### The specialisation `q = 1` -/

section Specialisation

open MvPowerSeries

/-- The exponent of the monomial `q^a x^b` in `ℚ[[q, x]]` (`q = X 0`, `x = X 1`). -/
private abbrev expQX (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

private theorem expQX_ne_zero {a b : ℕ} (h : a ≠ 0 ∨ b ≠ 0) : expQX a b ≠ 0 := by
  intro h0
  have h0' := DFunLike.congr_fun h0 0
  have h1' := DFunLike.congr_fun h0 1
  simp at h0' h1'
  omega

/-- The series `F ∈ ℚ[[q, x]]` with `[q^a x^b] F = 0` whenever `a > b`. -/
private def QDegLeXDeg (F : MvPowerSeries (Fin 2) ℚ) : Prop :=
  ∀ a b, b < a → coeff (expQX a b) F = 0

/-- The specialisation `q = 1`: `[x^b] ψ(F) = ∑_{a ≤ b} [q^a x^b] F`. -/
private def evalQOne (F : MvPowerSeries (Fin 2) ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun b => ∑ a ∈ range (b + 1), coeff (expQX a b) F

/-- The coefficient recurrence for `G = (1 - q x^k)⁻¹ F`, from `G = F + q x^k G`. -/
private theorem coeff_inv_one_sub_mul (k : ℕ) (F : MvPowerSeries (Fin 2) ℚ) (a b : ℕ) :
    coeff (expQX a b) ((1 - X 0 * X 1 ^ k)⁻¹ * F) = coeff (expQX a b) F +
      if 1 ≤ a ∧ k ≤ b then coeff (expQX (a - 1) (b - k)) ((1 - X 0 * X 1 ^ k)⁻¹ * F)
      else 0 := by
  set G := (1 - X 0 * X 1 ^ k : MvPowerSeries (Fin 2) ℚ)⁻¹ * F
  have hM : (X 0 * X 1 ^ k : MvPowerSeries (Fin 2) ℚ) = monomial (expQX 1 k) 1 := by
    rw [← pow_one (X 0), X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one]
  have hinv := MvPowerSeries.mul_inv_cancel (1 - X 0 * X 1 ^ k : MvPowerSeries (Fin 2) ℚ)
    (by simp)
  have hG : G = F + monomial (expQX 1 k) 1 * G := by
    rw [← hM]
    linear_combination F * hinv
  have hle : ∀ {a b a' b' : ℕ}, expQX a b ≤ expQX a' b' ↔ a ≤ a' ∧ b ≤ b' := by
    intro a b a' b'
    simp [Finsupp.le_def, Fin.forall_fin_two]
  have hsub : ∀ a b a' b' : ℕ, expQX a' b' - expQX a b = expQX (a' - a) (b' - b) := by
    intro a b a' b'
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hG]
  rw [map_add, coeff_monomial_mul]
  simp only [hle, hsub, one_mul]

private theorem qDegLeXDeg_inv_one_sub_mul {k : ℕ} (hk : 1 ≤ k) {F : MvPowerSeries (Fin 2) ℚ}
    (hF : QDegLeXDeg F) : QDegLeXDeg ((1 - X 0 * X 1 ^ k)⁻¹ * F) := by
  intro a
  induction a with
  | zero => intro b hb; omega
  | succ a ih =>
    intro b hb
    rw [coeff_inv_one_sub_mul, hF _ _ hb, zero_add]
    split_ifs with h
    · simpa using ih (b - k) (by omega)
    · rfl

private theorem evalQOne_inv_one_sub_mul {k : ℕ} (hk : 1 ≤ k) {F : MvPowerSeries (Fin 2) ℚ}
    (hF : QDegLeXDeg F) :
    evalQOne ((1 - X 0 * X 1 ^ k)⁻¹ * F) = (1 - PowerSeries.X ^ k)⁻¹ * evalQOne F := by
  set G := (1 - X 0 * X 1 ^ k : MvPowerSeries (Fin 2) ℚ)⁻¹ * F
  have hGl : QDegLeXDeg G := qDegLeXDeg_inv_one_sub_mul hk hF
  have hpsi : evalQOne G = evalQOne F + PowerSeries.X ^ k * evalQOne G := by
    ext b
    rw [map_add, PowerSeries.coeff_X_pow_mul']
    simp only [evalQOne, PowerSeries.coeff_mk]
    simp_rw [G, coeff_inv_one_sub_mul k F _ b]
    rw [sum_add_distrib]
    congr 1
    split_ifs with hkb
    · rw [sum_range_succ', ← sum_range_add_sum_Ico _ (by omega : b - k + 1 ≤ b)]
      have hIco : ∑ a ∈ Ico (b - k + 1) b, coeff (expQX a (b - k)) G = 0 :=
        sum_eq_zero fun a ha => hGl a (b - k) (by have := (mem_Ico.mp ha).1; omega)
      simpa [hkb] using hIco
    · exact sum_eq_zero fun a _ => if_neg fun h => hkb h.2
  have hne : PowerSeries.constantCoeff (1 - PowerSeries.X ^ k : PowerSeries ℚ) ≠ 0 := by
    rw [map_sub, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
    simp
  have h1 : (1 - PowerSeries.X ^ k) * evalQOne G = evalQOne F := by linear_combination hpsi
  rw [← h1, ← mul_assoc, PowerSeries.inv_mul_cancel _ hne, one_mul]

/-- `ψ(∏_{i ∈ s} (1 - q x^{k_i})⁻¹) = ∏_{i ∈ s} (1 - x^{k_i})⁻¹` when every `k_i ≥ 1`. -/
private theorem qDegLeXDeg_prod_and_evalQOne_prod {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (hk : ∀ i ∈ s, 1 ≤ k i) :
    QDegLeXDeg (∏ i ∈ s, (1 - X 0 * X 1 ^ k i)⁻¹) ∧
      evalQOne (∏ i ∈ s, (1 - X 0 * X 1 ^ k i)⁻¹) =
        ∏ i ∈ s, (1 - PowerSeries.X ^ k i : PowerSeries ℚ)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun a b h => ?_, ?_⟩
    · simp [coeff_one, expQX_ne_zero (by omega : a ≠ 0 ∨ b ≠ 0)]
    · ext b
      simp only [prod_empty]
      rw [evalQOne, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      rcases b with _ | b
      · simp [coeff_one]
      · rw [if_neg (by omega)]
        exact sum_eq_zero fun a _ => by rw [coeff_one, if_neg (expQX_ne_zero (by omega))]
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hk i (mem_insert_of_mem hi)
    have hj' := hk j (mem_insert_self j s)
    rw [prod_insert hj, prod_insert hj]
    exact ⟨qDegLeXDeg_inv_one_sub_mul hj' h1, by rw [evalQOne_inv_one_sub_mul hj' h1, h2]⟩

end Specialisation

/-! ### Regrouping the factors by `i + j` -/

section Regroup

open PowerSeries

/-- For `k < c`, there are `min(k + 1, r)` pairs `(i, j) ∈ [0, r) × [0, c)` with `i + j = k`. -/
private theorem card_filter_add_eq {r c k : ℕ} (hk : k < c) :
    #{p ∈ range r ×ˢ range c | p.1 + p.2 = k} = min (k + 1) r := by
  have h : {p ∈ range r ×ˢ range c | p.1 + p.2 = k} =
      (range (min (k + 1) r)).image fun i => (i, k - i) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi, hj⟩, hij⟩
      exact ⟨i, by omega, rfl, by omega⟩
    · rintro ⟨a, ha, rfl, rfl⟩
      omega
  rw [h, card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).1, card_range]

/-- The coefficient of `x^n` in `∏_{i < r, j < c} (1 - x^{i+j+1})⁻¹` is that of
`∏_{k < n} ((1 - x^{k+1})⁻¹)^{min(k+1, r)}` when `n ≤ c`. -/
private theorem coeff_prod_product_inv_one_sub_X_pow {r c n : ℕ} (hn : n ≤ c) :
    coeff n (∏ p ∈ range r ×ˢ range c, (1 - X ^ (p.1 + p.2 + 1) : PowerSeries ℚ)⁻¹) =
      coeff n (∏ k ∈ range n, ((1 - X ^ (k + 1) : PowerSeries ℚ)⁻¹) ^ min (k + 1) r) := by
  apply coeff_eq_of_mkModXPow_eq
  rw [map_prod, map_prod, ← prod_fiberwise_of_maps_to (t := range (r + c))
    (g := fun p : ℕ × ℕ => p.1 + p.2) fun p hp => by
      simp only [mem_product, mem_range] at hp ⊢
      omega,
    ← prod_range_mul_prod_Ico _ (by omega : n ≤ r + c)]
  have h1 : ∏ k ∈ Ico n (r + c), ∏ p ∈ range r ×ˢ range c with p.1 + p.2 = k,
      mkModXPow n (1 - X ^ (p.1 + p.2 + 1) : PowerSeries ℚ)⁻¹ = 1 :=
    prod_eq_one fun k hk => prod_eq_one fun p hp => mkModXPow_inv_one_sub_X_pow
      (by rw [(mem_filter.mp hp).2]; exact (mem_Ico.mp hk).1)
  rw [h1, mul_one]
  refine prod_congr rfl fun k hk => ?_
  rw [prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2], prod_const, map_pow,
    card_filter_add_eq (by have := mem_range.mp hk; omega)]

end Regroup

open PowerSeries PowerSeries.WithPiTopology in
/-- **Corollary 7.20.2**, (7.100) (p. 369). For `r ∈ ℙ`,
`∑_{π ∈ 𝒫(r)} x^{|π|} = ∏_{i ≥ 1} (1 - x^i)^{-min(i, r)}`, in `ℚ[[x]]` with the coefficientwise
(Pi) topology; `𝒫(r)` is the set of plane partitions with at most `r` rows. The product index is
`0`-based: the factor `i` here is the book's factor `i + 1`. -/
@[enumerative_combinatorics "cor_7_20_2"]
theorem hasSum_size_planePartitionsR (r : ℕ) (hr : 1 ≤ r) :
    HasSum (fun π : planePartitionsR r => (X ^ π.1.size : PowerSeries ℚ))
      (∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ min (i + 1) r) := by
  rw [hasSum_iff_hasSum_coeff]
  intro n
  set c := max n 1
  have hT := MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp
    (hasSum_trace_size_planePartitionsRC r c hr (le_max_right _ _))
  have hsum := hasSum_sum fun a (_ : a ∈ range (n + 1)) => hT (expQX a n)
  -- the coefficient of `q^a x^n` in `q^t x^s`, summed over `a ≤ n`, is `[s = n]` when `t ≤ s`
  have hcoeff : ∀ {t s : ℕ}, t ≤ s → ∑ a ∈ range (n + 1),
      MvPowerSeries.coeff (expQX a n)
        (MvPowerSeries.X 0 ^ t * MvPowerSeries.X 1 ^ s : MvPowerSeries (Fin 2) ℚ) =
      coeff n (X ^ s : PowerSeries ℚ) := by
    intro t s hts
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
      mul_one, PowerSeries.coeff_X_pow]
    have hexp : ∀ {a b a' b' : ℕ}, expQX a b = expQX a' b' ↔ a = a' ∧ b = b' := by
      intro a b a' b'
      refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
      · simpa using DFunLike.congr_fun h 0
      · simpa using DFunLike.congr_fun h 1
    simp_rw [MvPowerSeries.coeff_monomial, hexp]
    split_ifs with hn
    · subst hn
      simp only [and_true]
      rw [sum_ite_eq', if_pos (mem_range.mpr (Nat.lt_succ_of_le hts))]
    · exact sum_eq_zero fun a _ => if_neg fun h => hn h.2
  simp_rw [hcoeff (PlanePartition.trace_le_size _)] at hsum
  -- the value: `q = 1` in Theorem 7.20.1, then regroup and pass to the infinite product
  have hval : ∑ a ∈ range (n + 1), MvPowerSeries.coeff (expQX a n)
      (∏ i ∈ range r, ∏ j ∈ range c,
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ (i + j + 1) :
          MvPowerSeries (Fin 2) ℚ)⁻¹) =
      coeff n (∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ min (i + 1) r) := by
    have h := (qDegLeXDeg_prod_and_evalQOne_prod (range r ×ˢ range c) (fun p => p.1 + p.2 + 1)
      fun _ _ => by omega).2
    have hprod : ∏ i ∈ range r, ∏ j ∈ range c,
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ (i + j + 1) : MvPowerSeries (Fin 2) ℚ)⁻¹ =
        ∏ p ∈ range r ×ˢ range c,
          (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ (p.1 + p.2 + 1) :
            MvPowerSeries (Fin 2) ℚ)⁻¹ :=
      (prod_product' (s := range r) (t := range c) fun i j =>
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ (i + j + 1) :
          MvPowerSeries (Fin 2) ℚ)⁻¹).symm
    rw [coeff_tprod_inv_one_sub_X_pow_pow, ← coeff_prod_product_inv_one_sub_X_pow
      (le_max_left n 1), ← h, hprod, evalQOne, coeff_mk]
  rw [hval] at hsum
  -- the family: with `|π| = n`, `π ∈ 𝒫(r)` iff `π ∈ 𝒫(r, c)`
  have hfam : (planePartitionsR r).indicator (fun π => coeff n (X ^ π.size : PowerSeries ℚ)) =
      (planePartitionsRC r c).indicator fun π => coeff n (X ^ π.size : PowerSeries ℚ) := by
    funext π
    by_cases hπ : π.size = n
    · have hmem : π ∈ planePartitionsR r ↔ π ∈ planePartitionsRC r c := by
        have := π.numCols_le_size
        simp only [planePartitionsR, planePartitionsRC, Set.mem_ofPred_eq]
        omega
      by_cases hR : π ∈ planePartitionsR r
      · rw [Set.indicator_of_mem hR, Set.indicator_of_mem (hmem.mp hR)]
      · rw [Set.indicator_of_notMem hR, Set.indicator_of_notMem (mt hmem.mpr hR)]
    · simp [Set.indicator, coeff_X_pow, Ne.symm hπ]
  have h3 := (hasSum_subtype_iff_indicator
    (f := fun π : PlanePartition => coeff n (X ^ π.size : PowerSeries ℚ))
    (s := planePartitionsRC r c)).mp hsum
  rw [← hfam] at h3
  exact (hasSum_subtype_iff_indicator
    (f := fun π : PlanePartition => coeff n (X ^ π.size : PowerSeries ℚ))).mpr h3

open PowerSeries PowerSeries.WithPiTopology in
/-- **Corollary 7.20.3** (MacMahon, p. 369). `∑_{π} x^{|π|} = ∏_{i ≥ 1} (1 - x^i)^{-i}`, the sum
over all plane partitions, in `ℚ[[x]]` with the coefficientwise (Pi) topology. The product index
is `0`-based: the factor `i` here is the book's factor `i + 1`. -/
@[enumerative_combinatorics "cor_7_20_3"]
theorem hasSum_size_planePartition :
    HasSum (fun π : PlanePartition => (X ^ π.size : PowerSeries ℚ))
      (∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ (i + 1)) := by
  rw [hasSum_iff_hasSum_coeff]
  intro n
  set r := max n 1
  have h2 := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mp
    (hasSum_size_planePartitionsR r (le_max_right _ _)) n
  rw [coeff_tprod_inv_one_sub_X_pow_pow] at h2
  have hval : coeff n (∏ i ∈ range n, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ min (i + 1) r) =
      coeff n (∏' i : ℕ, ((1 - X ^ (i + 1) : PowerSeries ℚ)⁻¹) ^ (i + 1)) := by
    rw [coeff_tprod_inv_one_sub_X_pow_pow]
    congr 1
    exact prod_congr rfl fun i hi => by
      rw [min_eq_left (by have := mem_range.mp hi; omega)]
  rw [hval] at h2
  -- with `|π| = n`, `π ∈ 𝒫(r)` since `ℓ₁(π) ≤ |π|`
  have hfam : (planePartitionsR r).indicator (fun π => coeff n (X ^ π.size : PowerSeries ℚ)) =
      fun π => coeff n (X ^ π.size : PowerSeries ℚ) := by
    funext π
    by_cases hπ : π.size = n
    · refine Set.indicator_of_mem ?_ _
      have := π.numRows_le_size
      simp only [planePartitionsR, Set.mem_ofPred_eq]
      omega
    · simp [Set.indicator, coeff_X_pow, Ne.symm hπ]
  have h3 := (hasSum_subtype_iff_indicator
    (f := fun π : PlanePartition => coeff n (X ^ π.size : PowerSeries ℚ))
    (s := planePartitionsR r)).mp h2
  rwa [hfam] at h3

open MvPowerSeries MvPowerSeries.WithPiTopology in
/-- **Theorem 7.20.4** (p. 370). Fix `r ∈ ℙ`. Then, with `𝒮(r)` the symmetric plane partitions
with at most `r` rows,
`∑_{σ ∈ 𝒮(r)} q^{tr(σ)} x^{|σ|} = ∏_{i=1}^r (1 - q x^{2i-1})^{-1}`
`  · ∏_{1 ≤ i < j ≤ r} (1 - q² x^{2(i+j-1)})^{-1}`,
as a sum in `ℚ[[q, x]]` (`q = X 0`, `x = X 1`) for the coefficientwise topology. Indices are
`0`-based: the book's `i, j ∈ [r]` are `i + 1, j + 1` with `i, j < r`, so `2i - 1` becomes
`2 * i + 1` and `2(i + j - 1)` becomes `2 * (i + j + 1)`. The hypothesis `1 ≤ r` is the book's
`r ∈ ℙ` (for `r = 0` both sides are `1`). -/
@[enumerative_combinatorics "thm_7_20_4"]
theorem hasSum_trace_size_symmPlanePartitionsR (r : ℕ) (hr : 1 ≤ r) :
    HasSum (fun σ : symmPlanePartitionsR r =>
        (X 0 ^ σ.1.trace * X 1 ^ σ.1.size : MvPowerSeries (Fin 2) ℚ))
      ((∏ i ∈ range r, (1 - X 0 * X 1 ^ (2 * i + 1) : MvPowerSeries (Fin 2) ℚ)⁻¹) *
        ∏ j ∈ range r, ∏ i ∈ range j,
          (1 - X 0 ^ 2 * X 1 ^ (2 * (i + j + 1)) : MvPowerSeries (Fin 2) ℚ)⁻¹) := by
  -- The hypothesis `1 ≤ r` (the book's `r ∈ ℙ`) is not needed.
  have _ := hr
  have hfun : (fun σ : symmPlanePartitionsR r =>
      (X 0 ^ σ.1.trace * X 1 ^ σ.1.size : MvPowerSeries (Fin 2) ℚ)) =
      fun σ => monomial (Finsupp.single 0 σ.1.trace + Finsupp.single 1 σ.1.size) 1 :=
    funext fun σ => X_zero_pow_mul_X_one_pow_eq_monomial _ _
  rw [hfun, prod_inv_one_sub_eq_prod_upperTriangleBox, hasSum_iff_hasSum_coeff]
  exact fun e => hasSum_coeff_monomial_of_equiv _ _ _ (fun p _ => upperCellTraceSizeExp_ne_zero p) e
    (symmPlanePartitionsRFiberEquiv r e)

open PowerSeries PowerSeries.WithPiTopology in
/-- **Corollary 7.20.5** (p. 371). With `𝒮` the set of all symmetric plane partitions,
`∑_{σ ∈ 𝒮} x^{|σ|} = ∏_{i ≥ 1} 1 / ((1 - x^{2i-1}) (1 - x^{2i})^{⌊i/2⌋})`,
as a sum in `ℚ[[x]]` for the coefficientwise topology (as in Corollaries 7.20.2 and 7.20.3).
Indices are `0`-based: the book's factor `i ≥ 1` is `i + 1` with `i : ℕ`, so `2i - 1`, `2i` and
`⌊i/2⌋` become `2 * i + 1`, `2 * i + 2` and `(i + 1) / 2`. -/
@[enumerative_combinatorics "cor_7_20_5"]
theorem hasSum_size_isSymmetric_planePartition :
    HasSum (fun σ : {σ : PlanePartition // σ.IsSymmetric} => (X ^ σ.1.size : PowerSeries ℚ))
      (∏' i : ℕ, ((1 - X ^ (2 * i + 1) : PowerSeries ℚ)⁻¹ *
        (1 - X ^ (2 * i + 2) : PowerSeries ℚ)⁻¹ ^ ((i + 1) / 2))) := by
  rw [hasSum_iff_hasSum_coeff]
  intro n
  have hdvd : ∀ i, (X ^ (i + 1) : PowerSeries ℚ) ∣
      (1 - X ^ (2 * i + 1) : PowerSeries ℚ)⁻¹ * (1 - X ^ (2 * i + 2) : PowerSeries ℚ)⁻¹ ^
        ((i + 1) / 2) - 1 := fun i =>
    dvd_mul_sub_one_of_dvd_sub_one
      ((pow_dvd_pow _ (by omega)).trans (X_pow_dvd_inv_one_sub_X_pow_sub_one (by omega)))
      (((pow_dvd_pow _ (by omega)).trans (X_pow_dvd_inv_one_sub_X_pow_sub_one (by omega))).trans
        (sub_one_dvd_pow_sub_one _ _))
  rw [coeff_tprod_eq_coeff_prod_range_of_X_pow_dvd_sub_one hdvd,
    prod_inv_one_sub_eq_prod_upperCellsSumLt]
  have hfun : (fun σ : {σ : PlanePartition // σ.IsSymmetric} =>
      coeff n (X ^ σ.1.size : PowerSeries ℚ)) = fun σ =>
        MvPowerSeries.coeff (Finsupp.single () n)
          (MvPowerSeries.monomial (Finsupp.single () σ.1.size) (1 : ℚ)) :=
    funext fun σ => by rw [X_pow_eq_monomial_single_unit]; rfl
  rw [hfun]
  exact hasSum_coeff_monomial_of_equiv (fun σ : {σ : PlanePartition // σ.IsSymmetric} =>
    Finsupp.single () σ.1.size) _ _ (fun p _ => upperCellSizeExp_ne_zero p) (Finsupp.single () n)
    (symmPlanePartitionSizeFiberEquiv n)


end

end EnumerativeCombinatorics
