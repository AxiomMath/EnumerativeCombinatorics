/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.SymmetricFunction.Basic
public import EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.RestrictVars
public import EnumerativeCombinatorics.SymmetricFunction.Bialternant.VerticalStrip
public import EnumerativeCombinatorics.SymmetricFunction.JacobiTrudi.TableauPaths

/-!
# The Jacobi-Trudi identity: the proof by lattice paths (Section 7.16)

The coefficient of `x^e` in the complete homogeneous symmetric polynomial `h_m(x_0, …, x_γ)` is `1`
if `e` has degree `m` and `0` otherwise (from `coeff_hsymm` of
`EnumerativeCombinatorics.SymmetricFunction.FiniteVariables.RestrictVars`), and the coefficient
of `x^d` in a determinant of power series depends only on the coefficients of `x^e`, `e ≤ d`, of its
entries. These are the two facts behind the passage `N → ∞` in the First Proof of the Jacobi-Trudi
identity (Theorem 7.16.1 of Stanley, *Enumerative Combinatorics* Vol. 2, p. 342).

Let `ℓ(λ) ≤ n` and `μ ⊆ λ`. Reading the rows of a semistandard tableau `T` of shape `λ/μ` with
entries `≤ γ` as lattice paths (`tableauPaths`) is a bijection onto the nonintersecting `n`-paths
of type `(λ + δ, μ + δ, γ, 0)`, under which the weight of the paths is
`∏_{i < n} ∏_{μ_i ≤ c < λ_i} x_{γ - T(i, c)}`. With the Lindström-Gessel-Viennot theorem
(Theorem 2.7.1 of Volume 1, `EnumerativeCombinatorics.nonintersectingWeight_eq_det`), whose
hypothesis holds by `nonintersectingNPaths_comp_perm_eq_empty`, this gives
`∑_T ∏ x_{γ - T(i, c)} = det [h(α_j - β_i; γ, 0)]`: Steps 1-3 of the First Proof of the
Jacobi-Trudi identity (Theorem 7.16.1 of Stanley, *Enumerative Combinatorics* Vol. 2, p. 342).

Lemmas for Section 7.16 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999),
pp. 342-343: the Jacobi-Trudi identity `s_{λ/μ} = det(h_{λ_i - μ_j - i + j})_{i,j=1}^n` for
`ℓ(λ) ≤ n` and `μ ⊆ λ` (Theorem 7.16.1), by the book's First Proof, is in
`EnumerativeCombinatorics.SymmetricFunction.JacobiTrudi`.

Fix an exponent vector `d` and `γ` at least every index in its support. By the
Lindström-Gessel-Viennot theorem (Theorem 2.7.1 of Volume 1), applied to the lattice paths of the
rows of the semistandard tableaux of shape `λ/μ` with entries `≤ γ`
(`EnumerativeCombinatorics.finsum_prod_X_sub_eq_det_chainSum`), the sum of the monomials
`∏ x_{γ - T(i, c)}` of these tableaux is the determinant of the polynomials
`h(λ_j - μ_i - j + i; γ, 0) = h_{λ_j - μ_i - j + i}(x_0, …, x_γ)`. Reversing the variables
`x_0, …, x_γ`, which fixes these symmetric polynomials, turns the left side into the sum of the
`x^T`, whose coefficient of `x^d` is the skew Kostka number `K_{λ/μ, d}`. Finally the coefficient
of `x^d` of a determinant of power series only depends on the coefficients of `x^e`, `e ≤ d`, of
its entries, and for these `e` the coefficients of `h_k` and of `h_k(x_0, …, x_γ)` agree.

## Main definitions

* `EnumerativeCombinatorics.coeffLEIdeal`: the ideal of the power series whose
  coefficients of `x^e` vanish for all `e ≤ d`.

## Main results

* `EnumerativeCombinatorics.coeff_rename_val_hsymm`: the coefficients of
  `h_m(x_0, …, x_γ)` in the variables `x_0, x_1, …`.
* `EnumerativeCombinatorics.coeff_det_eq_coeff_det`: the coefficient of `x^d` in a
  determinant of power series.

* `EnumerativeCombinatorics.bijOn_tableauPaths`: the bijection.
* `EnumerativeCombinatorics.finsum_prod_X_sub_eq_det_chainSum`: the determinant formula.

* `EnumerativeCombinatorics.sum_antitone_eq_sum_sym`: summing over weakly decreasing maps
  is summing over multisets.
* `EnumerativeCombinatorics.coeff_sum_prod_X`: the coefficient of `x^d` of the sum of the
  monomials of the tableaux with bounded entries is `K_{λ/μ, d}`.

## Implementation notes

The book takes the paths of the rows of a reverse tableau between heights `N` and `1`; here they
are the paths of the rows of an ordinary tableau, the entry `t` giving a horizontal step at height
`γ - t`, and the reversal of the variables replaces Proposition 7.10.4.

## References

* [R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 7.16][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

section Hsymm

variable {R : Type*} [CommSemiring R]

/-- The coefficient of `x^e` in `h_m(x_0, …, x_γ)`, for `e` supported in `{0, …, γ}`. -/
theorem coeff_rename_val_hsymm (γ m : ℕ) {e : ℕ →₀ ℕ} (he : ∀ k ∈ e.support, k ≤ γ) :
    MvPolynomial.coeff e (MvPolynomial.rename Fin.val (MvPolynomial.hsymm (Fin (γ + 1)) R m)) =
      if e.degree = m then 1 else 0 := by
  have hrange : (e.support : Set ℕ) ⊆ Set.range (Fin.val : Fin (γ + 1) → ℕ) := fun k hk =>
    ⟨⟨k, Nat.lt_succ_of_le (he k hk)⟩, rfl⟩
  rw [← Finsupp.mapDomain_comapDomain _ Fin.val_injective e hrange,
    MvPolynomial.coeff_rename_mapDomain _ Fin.val_injective, coeff_hsymm,
    Finsupp.degree_mapDomain]

end Hsymm

section Det

variable {σ R : Type*} [CommRing R]

/-- The ideal of the power series whose coefficients of `x^e` vanish for all `e ≤ d`. -/
def coeffLEIdeal (d : σ →₀ ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ e ≤ d, MvPowerSeries.coeff e f = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun ha hb e he => by rw [map_add, ha e he, hb e he, add_zero]
  smul_mem' := fun c f hf e he => by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [hf p.2 ((le_add_self).trans ((mem_antidiagonal.mp hp).le.trans he)), mul_zero]

/-- A power series is in `coeffLEIdeal d` iff its coefficients of `x^e` vanish for all `e ≤ d`. -/
theorem mem_coeffLEIdeal {d : σ →₀ ℕ} {f : MvPowerSeries σ R} :
    f ∈ coeffLEIdeal d ↔ ∀ e ≤ d, MvPowerSeries.coeff e f = 0 :=
  Iff.rfl

/-- The coefficient of `x^d` in the determinant of a matrix of power series depends only on the
coefficients of `x^e`, `e ≤ d`, of its entries. -/
theorem coeff_det_eq_coeff_det {n : Type*} [Fintype n] [DecidableEq n] {d : σ →₀ ℕ}
    {M M' : Matrix n n (MvPowerSeries σ R)}
    (h : ∀ i j, ∀ e ≤ d, MvPowerSeries.coeff e (M i j) = MvPowerSeries.coeff e (M' i j)) :
    MvPowerSeries.coeff d M.det = MvPowerSeries.coeff d M'.det := by
  have hq : Ideal.Quotient.mk (coeffLEIdeal d) M.det =
      Ideal.Quotient.mk (coeffLEIdeal d) M'.det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    exact Ideal.Quotient.eq.mpr (mem_coeffLEIdeal.mpr fun e he => by
      rw [map_sub, h i j e he, sub_self])
  have := mem_coeffLEIdeal.mp (Ideal.Quotient.eq.mp hq) d le_rfl
  rwa [map_sub, sub_eq_zero] at this

end Det

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open Finset

/-- Two skew semistandard tableaux of the same shape with equal entry functions are equal. -/
theorem SkewSemistandardYoungTableau.ext_entry {lam mu : YoungDiagram}
    {T T' : SkewSemistandardYoungTableau lam mu} (h : T.entry = T'.entry) : T = T' := by
  cases T
  cases T'
  simp only at h
  subst h
  rfl

variable {n γ : ℕ} {lam mu : YoungDiagram}

/-- A cell `(i, j)` lies outside `μ` iff the length of row `i` of `μ` is at most `j`. -/
theorem notMem_iff_rowLen_le {i j : ℕ} : (i, j) ∉ mu ↔ mu.rowLen i ≤ j := by
  rw [YoungDiagram.mem_iff_lt_rowLen, not_lt]

variable (γ lam mu) in
/-- The skew semistandard tableaux of shape `λ/μ` with all entries `≤ γ`. -/
def boundedTableaux : Set (SkewSemistandardYoungTableau lam mu) :=
  {T | ∀ i j, T.entry i j ≤ γ}

/-- The entries of a skew semistandard tableau weakly increase along each row of `λ/μ`. -/
theorem rowWeak_of_tableau (T : SkewSemistandardYoungTableau lam mu) :
    ∀ i < n, ∀ c c', mu.rowLen i ≤ c → c ≤ c' → c' < lam.rowLen i → T.entry i c ≤ T.entry i c' :=
  fun _ _ _ _ hc hcc' hc' => (eq_or_lt_of_le hcc').elim (fun h => h ▸ le_rfl)
    fun h => T.row_weak' h (YoungDiagram.mem_iff_lt_rowLen.mpr hc') (notMem_iff_rowLen_le.mpr hc)

/-- Reading the rows of a tableau as lattice paths is a bijection from the semistandard
tableaux of shape `λ/μ` with entries `≤ γ` onto the nonintersecting `n`-paths of type
`(λ + δ, μ + δ, γ, 0)`. -/
theorem bijOn_tableauPaths (hlam : lam.colLen 0 ≤ n) (hmu : mu ≤ lam) :
    Set.BijOn (fun T : SkewSemistandardYoungTableau lam mu => tableauPaths n γ lam mu T.entry)
      (boundedTableaux γ lam mu)
      (nonintersectingNPaths (shiftedRows n lam) (shiftedRows n mu) (fun _ => γ)
        (fun _ => 0)) := by
  refine ⟨fun T hT => ⟨tableauPaths_mem_nPathsOfType hmu (fun i _ c _ _ => hT i c)
      (rowWeak_of_tableau T), not_isIntersecting_tableauPaths fun i _ c hc hc' =>
      T.col_strict' (Nat.lt_succ_self i) (YoungDiagram.mem_iff_lt_rowLen.mpr hc')
        (notMem_iff_rowLen_le.mpr hc)⟩, fun T hT T' hT' h => ?_, fun L hL => ?_⟩
  · refine SkewSemistandardYoungTableau.ext_entry (funext fun i => funext fun c => ?_)
    by_cases hc : (i, c) ∈ lam ∧ (i, c) ∉ mu
    · have hi := lt_of_mem_of_colLen_le hlam hc.1
      have := congrFun h ⟨i, hi⟩
      simp only [tableauPaths] at this
      exact eqOn_of_rowPath_eq (fun c _ _ => hT i c) (rowWeak_of_tableau T i hi)
        (fun c _ _ => hT' i c) (rowWeak_of_tableau T' i hi) this
        (notMem_iff_rowLen_le.mp hc.2) (YoungDiagram.mem_iff_lt_rowLen.mp hc.1)
    · have h' : (i, c) ∉ lam ∨ (i, c) ∈ mu := by tauto
      rw [T.zeros' h', T'.zeros' h']
  · obtain ⟨e, hγ, hf, he0, rfl⟩ := exists_tableauPaths_eq hmu hL.1
    have hcol : ∀ k, k + 1 < n → ∀ c, mu.rowLen k ≤ c → c < lam.rowLen (k + 1) →
        e k c < e (k + 1) c := by
      intro k hk c hc hc'
      by_contra hle
      exact hL.2 (isIntersecting_tableauPaths hγ hf hk hc hc' (not_lt.mp hle))
    have hzero : ∀ {i j : ℕ}, (i, j) ∉ lam ∨ (i, j) ∈ mu → e i j = 0 := by
      intro i j h
      refine he0 i j fun ⟨_, h1, h2⟩ => ?_
      rcases h with h | h
      · exact h (YoungDiagram.mem_iff_lt_rowLen.mpr h2)
      · exact notMem_iff_rowLen_le.mpr h1 h
    let T : SkewSemistandardYoungTableau lam mu :=
      { inner_le := hmu
        entry := e
        row_weak' := fun {i j₁ j₂} h hj₂ hj₁ =>
          hf i (lt_of_mem_of_colLen_le hlam hj₂) j₁ j₂ (notMem_iff_rowLen_le.mp hj₁) h.le
            (YoungDiagram.mem_iff_lt_rowLen.mp hj₂)
        col_strict' := fun {i₁ i₂ j} h hj₂ hj₁ => by
          have hi₂ := lt_of_mem_of_colLen_le hlam hj₂
          have hj₂' := YoungDiagram.mem_iff_lt_rowLen.mp hj₂
          have hj₁' := notMem_iff_rowLen_le.mp hj₁
          induction i₂, h using Nat.le_induction with
          | base => exact hcol i₁ hi₂ j hj₁' hj₂'
          | succ k hk ih =>
            have hlen := lam.rowLen_anti k (k + 1) (Nat.le_succ k)
            refine (ih (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)) (by omega)
              (by omega)).trans (hcol k hi₂ j ?_ hj₂')
            exact (mu.rowLen_anti i₁ k (by omega)).trans hj₁'
        zeros' := hzero }
    refine ⟨T, fun i j => ?_, rfl⟩
    by_cases h : (i, j) ∈ lam ∧ (i, j) ∉ mu
    · exact hγ i (lt_of_mem_of_colLen_le hlam h.1) j (notMem_iff_rowLen_le.mp h.2)
        (YoungDiagram.mem_iff_lt_rowLen.mp h.1)
    · rw [show T.entry i j = 0 from hzero (by tauto)]
      exact Nat.zero_le γ

/-- Steps 1-3 of the First Proof of Theorem 7.16.1: the sum over the semistandard tableaux `T` of
shape `λ/μ` with entries `≤ γ` of `∏_{i < n} ∏_{μ_i ≤ c < λ_i} x_{γ - T(i, c)}` is the
determinant `det [h(α_j - β_i; γ, 0)]`, `α = λ + δ`, `β = μ + δ`. -/
theorem finsum_prod_X_sub_eq_det_chainSum (hlam : lam.colLen 0 ≤ n) (hmu : mu ≤ lam) :
    ∑ᶠ T ∈ boundedTableaux γ lam mu,
        ∏ i : Fin n, ∏ c ∈ Ico (mu.rowLen i) (lam.rowLen i), MvPolynomial.X (γ - T.entry i c) =
      (Matrix.of fun i j : Fin n =>
        chainSum ((shiftedRows n lam j : ℤ) - shiftedRows n mu i) γ 0).det := by
  rw [finsum_mem_eq_of_bijOn _ (bijOn_tableauPaths (γ := γ) hlam hmu)
      (g := nPathWeight) fun T hT => (nPathWeight_tableauPaths (fun i _ c _ _ => hT i c)
        (rowWeak_of_tableau T)).symm]
  exact nonintersectingWeight_eq_det _ _ _ _ fun w hw =>
    nonintersectingNPaths_comp_perm_eq_empty (strictAnti_shiftedRows (n := n) lam)
      (strictAnti_shiftedRows (n := n) mu) γ hw

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPolynomial Finset

/-- Summing over the weakly decreasing maps `Fin m → Fin (γ + 1)` is summing over the multisets
of size `m` of their values. -/
theorem sum_antitone_eq_sum_sym {M : Type*} [AddCommMonoid M] (m γ : ℕ)
    (f : Multiset (Fin (γ + 1)) → M) :
    ∑ k : Fin m → Fin (γ + 1) with ∀ a b, a ≤ b → k b ≤ k a, f (univ.val.map k) =
      ∑ s : Sym (Fin (γ + 1)) m, f (s : Multiset (Fin (γ + 1))) := by
  classical
  refine Finset.sum_nbij' (fun k => Sym.mk (univ.val.map k) (by simp))
    (fun s a => ((s : Multiset (Fin (γ + 1))).sort (· ≥ ·)).get ⟨a, by simp⟩)
    (fun _ _ => mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s _
    simp only [mem_filter, mem_univ, true_and]
    intro a b hab
    rcases hab.lt_or_eq with h | rfl
    · exact List.pairwise_iff_get.mp (Multiset.pairwise_sort _ (· ≥ ·)) _ _ h
    · exact le_rfl
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    have : (Multiset.map k univ.val).sort (· ≥ ·) = List.ofFn k :=
      List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
        (List.pairwise_ofFn.mpr fun i j hij => hk _ _ hij.le)
        (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Fin.univ_val_map])
    funext a
    simp only [Sym.coe_mk]
    rw [List.get_of_eq this]
    simp
  · intro s _
    apply Sym.ext
    rw [Sym.coe_mk, Fin.univ_val_map]
    conv_rhs => rw [← Multiset.sort_eq (s : Multiset (Fin (γ + 1))) (· ≥ ·)]
    congr 1
    apply List.ext_get <;> simp

/-! ### Reversing the variables `x_0, …, x_γ` -/

/-- The reversal `k ↦ γ - k` of the indices `0, …, γ`, fixing the indices `> γ`. -/
def revVar (γ k : ℕ) : ℕ :=
  if k ≤ γ then γ - k else k

/-- The reversal `revVar γ` sends `γ - t` to `t` for `t ≤ γ`. -/
theorem revVar_sub {γ t : ℕ} (ht : t ≤ γ) : revVar γ (γ - t) = t := by
  rw [revVar, if_pos (Nat.sub_le γ t)]
  omega

/-! ### The sum over bounded tableaux -/

section BoundedTableaux

variable {n : ℕ} {lam mu : YoungDiagram}

/-- If `ℓ(λ) ≤ n`, there are finitely many skew semistandard tableaux of shape `λ/μ` with all
entries `≤ γ`. -/
theorem boundedTableaux_finite (hlam : lam.colLen 0 ≤ n) (γ : ℕ) :
    (boundedTableaux γ lam mu).Finite := by
  have hinj : Set.InjOn (fun (T : SkewSemistandardYoungTableau lam mu)
      (p : Fin n × Fin (lam.rowLen 0)) => T.entry p.1 p.2) (boundedTableaux γ lam mu) := by
    intro T _ T' _ h
    refine SkewSemistandardYoungTableau.ext_entry (funext fun i => funext fun j => ?_)
    by_cases hc : (i, j) ∈ lam
    · have hi := lt_of_mem_of_colLen_le hlam hc
      have hj : j < lam.rowLen 0 := (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le
        (lam.rowLen_anti 0 i (Nat.zero_le i))
      exact congrFun h (⟨i, hi⟩, ⟨j, hj⟩)
    · rw [T.zeros' (Or.inl hc), T'.zeros' (Or.inl hc)]
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Set.Finite.pi (t := fun _ => Set.Iic γ) fun _ => Set.finite_Iic γ).subset ?_
  rintro _ ⟨T, hT, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_const]
  exact fun p => hT _ _

/-- A product over the cells of `λ/μ`, `ℓ(λ) ≤ n`, row by row. -/
theorem prod_cells_sdiff_eq {M : Type*} [CommMonoid M] (hlam : lam.colLen 0 ≤ n)
    (g : ℕ × ℕ → M) :
    ∏ p ∈ lam.cells \ mu.cells, g p =
      ∏ i : Fin n, ∏ c ∈ Ico (mu.rowLen i) (lam.rowLen i), g (i, c) := by
  rw [prod_finset_product _ (range n) (fun i => Ico (mu.rowLen i) (lam.rowLen i)) fun p => ?_,
    ← Fin.prod_univ_eq_prod_range (fun i => ∏ c ∈ Ico (mu.rowLen i) (lam.rowLen i), g (i, c))]
  obtain ⟨i, j⟩ := p
  simp only [mem_sdiff, YoungDiagram.mem_cells, mem_range, mem_Ico,
    YoungDiagram.mem_iff_lt_rowLen, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_mem_of_colLen_le hlam (YoungDiagram.mem_iff_lt_rowLen.mpr h1), h2, h1⟩
  · rintro ⟨-, h2, h1⟩
    exact ⟨h1, h2⟩

/-- The coefficient of `x^d`, `d` supported in `{0, …, γ}`, of the sum of the monomials `x^T` of
the tableaux with entries `≤ γ` is the skew Kostka number `K_{λ/μ, d}`. -/
theorem coeff_sum_prod_X (hlam : lam.colLen 0 ≤ n) (γ : ℕ) {d : ℕ →₀ ℕ}
    (hd : ∀ k ∈ d.support, k ≤ γ) :
    coeff d (∑ T ∈ (boundedTableaux_finite (mu := mu) hlam γ).toFinset,
        ∏ p ∈ lam.cells \ mu.cells, (X (T p.1 p.2) : MvPolynomial ℕ ℤ)) =
      skewKostka lam mu d := by
  classical
  have hX : ∀ T : SkewSemistandardYoungTableau lam mu,
      ∏ p ∈ lam.cells \ mu.cells, (X (T p.1 p.2) : MvPolynomial ℕ ℤ) =
        monomial (∑ p ∈ lam.cells \ mu.cells, Finsupp.single (T p.1 p.2) 1) 1 := fun T => by
    rw [monomial_sum_one]
    rfl
  have hcf : ∀ T : SkewSemistandardYoungTableau lam mu,
      (∑ p ∈ lam.cells \ mu.cells, Finsupp.single (T p.1 p.2) 1) = d ↔
        ∀ k, T.content k = d k := fun T => by
    rw [Finsupp.ext_iff]
    refine forall_congr' fun k => ?_
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, sum_boole, Nat.cast_id]
    rfl
  simp only [hX, coeff_sum, coeff_monomial, sum_boole, hcf]
  rw [skewKostka, ← Nat.card_eq_finsetCard]
  norm_cast
  refine Nat.card_congr (Equiv.subtypeEquivRight fun T => ?_)
  simp only [mem_filter, Set.Finite.mem_toFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i j => ?_, h⟩⟩
  by_cases hc : (i, j) ∈ lam ∧ (i, j) ∉ mu
  · have hpos : 0 < T.content (T i j) :=
      card_pos.mpr ⟨(i, j), mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc.1, hc.2⟩, rfl⟩⟩
    rw [h] at hpos
    exact hd _ (Finsupp.mem_support_iff.mpr hpos.ne')
  · rw [T.zeros' (by tauto)]
    exact Nat.zero_le γ

end BoundedTableaux

end EnumerativeCombinatorics
