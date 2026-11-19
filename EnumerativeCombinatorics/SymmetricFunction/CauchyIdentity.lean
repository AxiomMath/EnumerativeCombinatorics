/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.YoungTableau.RSK
public import EnumerativeCombinatorics.SymmetricFunction.Cauchy.Kernel
public import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
public import EnumerativeCombinatorics.SymmetricFunction.Basis.CompleteHomogeneous
public import EnumerativeCombinatorics.SymmetricFunction.Specialization.ExponentialCoeff
public import EnumerativeCombinatorics.SymmetricFunction.Schur.Kostka

/-!
# The Cauchy identity (Section 7.12)

Section 7.12 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 322-324: the
Cauchy identity `∏_{i,j} (1 - x_i y_j)⁻¹ = ∑_λ s_λ(x) s_λ(y)` (Theorem 7.12.1), the
orthonormality of the Schur functions (Corollary 7.12.2), and Corollaries 7.12.3-7.12.6:
`∑_λ K_{λμ} K_{λν} = N_{μν} = ⟨h_μ, h_ν⟩`, `h_μ = ∑_λ K_{λμ} s_λ`, `h_1ⁿ = ∑_λ f^λ s_λ` and
`∑_λ (f^λ)² = n!`. Also the unnumbered claim of p. 323 that an integral orthogonal matrix is a
signed permutation matrix.

From the RSK bijection (Theorem 7.11.5) we deduce the counting facts behind Corollaries
7.12.3-7.12.6: the `ℕ`-matrices with `row(A) = α`, `col(A) = β` correspond to the pairs `(P, Q)`
of semistandard tableaux of the same shape with `type(P) = α`, `type(Q) = β`, and hence
`N_{αβ} = ∑_{λ ⊢ n} K_{λα} K_{λβ}` for `|α| = n`. A tableau of shape `μ` has a type of size
`|μ|`, so a Kostka number `K_{μα}` vanishes unless `μ` has `|α|` cells (p. 322).

Let `K` be the Kostka matrix on `Par(n)`, `K_{λμ} = K_{λ, x^μ}`, and `N` the Gram matrix
`N_{λμ} = [x^λ] h_μ` defining the scalar product in degree `n`. The identity
`∑_λ K_{λμ} K_{λν} = N_{μν}` (Corollary 7.12.3) says `N = Kᵀ K`. Since `K` is unitriangular
for a linear extension of dominance order, `det K = 1`, so `N` is invertible over every
commutative ring and `K N⁻¹ Kᵀ = 1`. As `[x^ν] s_λ = K_{λν}`, this is `⟨s_λ, s_μ⟩ = δ_{λμ}`
(Corollary 7.12.2); likewise `⟨h_μ, h_ν⟩ = (Nᵀ N⁻¹ N)_{μν} = N_{νμ}`.

The Cauchy kernel `cauchyKernel R` is defined coefficientwise (its coefficient of `x^α y^β` is
`N_{αβ}`); that it is the product `∏_{i,j} (1 - x_i y_j)⁻¹` is Proposition 7.5.3. Series converge
in the product topology of `MvPowerSeries` (`MvPowerSeries.WithPiTopology`). Statements hold over
any commutative ring `R`.

## Main results

* `EnumerativeCombinatorics.degree_eq_card_of_tabContent_eq`: a tableau of shape `μ` has a
  type of size `|μ|`.
* `EnumerativeCombinatorics.kostka_eq_zero_of_card_ne`: `K_{μα} = 0` unless `|μ| = |α|`.
* `EnumerativeCombinatorics.nonempty_equiv_natMatrix_tableauPairs`,
  `EnumerativeCombinatorics.natMatrixCount_eq_sum_kostka_mul_kostka`: the `ℕ`-matrices and the
  pairs of tableaux, and `N_{αβ} = ∑_{λ ⊢ n} K_{λα} K_{λβ}`.
* `EnumerativeCombinatorics.hallGram_eq_transpose_mul`: `N = Kᵀ K`.
* `EnumerativeCombinatorics.kostkaMatrix_mul_inv_hallGram_mul_transpose`: `K N⁻¹ Kᵀ = 1`.

## Implementation notes

Both counting statements come from one abstract fact (`nonempty_equiv_tableauPairs`): a
map `r` into pairs of row lists that hits each admissible pair `(ssytRows P, ssytRows Q)` exactly
once identifies its domain with the admissible pairs of tableaux of the same shape. Sums over
shapes become sums over `Par(n)` through `youngDiagramOf` (`card_tableauPairs_eq_sum`).

## References

* [Stanley, *Enumerative Combinatorics* Vol. 2][stanley1999]
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-- The type of a semistandard tableau of shape `μ` has size `|μ|` (p. 322). -/
@[enumerative_combinatorics "lem_7_12_p322_tabContent_sum"]
theorem degree_eq_card_of_tabContent_eq {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (α : ℕ →₀ ℕ) (h : ∀ k, tabContent T k = α k) : α.degree = μ.cells.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c : ℕ × ℕ => T c.1 c.2) (t := α.support)]
  · exact Finset.sum_congr rfl fun k _ => (h k).symm
  · intro c hc
    rw [Finset.mem_coe, Finsupp.mem_support_iff, ← h, tabContent]
    exact Finset.card_ne_zero.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries

/-- Pairs of tableaux of the same shape: equality from equality of the two `Σ`-components. -/
theorem sigma_pair_eq {μ ν : YoungDiagram} {P Q : SemistandardYoungTableau μ}
    {P' Q' : SemistandardYoungTableau ν}
    (hP : (⟨μ, P⟩ : Σ μ : YoungDiagram, SemistandardYoungTableau μ) = ⟨ν, P'⟩)
    (hQ : (⟨μ, Q⟩ : Σ μ : YoungDiagram, SemistandardYoungTableau μ) = ⟨ν, Q'⟩) :
    (⟨μ, (P, Q)⟩ : Σ μ : YoungDiagram, SemistandardYoungTableau μ × SemistandardYoungTableau μ) =
      ⟨ν, (P', Q')⟩ := by
  obtain ⟨rfl, hP⟩ := Sigma.mk.inj_iff.mp hP
  obtain ⟨-, hQ⟩ := Sigma.mk.inj_iff.mp hQ
  cases eq_of_heq hP
  cases eq_of_heq hQ
  rfl

/-- If `r : X → List (List ℕ) × List (List ℕ)` sends every `x` to `(ssytRows P, ssytRows Q)` for
some admissible pair `(P, Q)` of tableaux of the same shape, and every admissible pair is hit by
exactly one `x`, then `X` is equivalent to the admissible pairs. -/
theorem nonempty_equiv_tableauPairs {X : Type*} (r : X → List (List ℕ) × List (List ℕ))
    (S : ∀ μ : YoungDiagram, SemistandardYoungTableau μ → SemistandardYoungTableau μ → Prop)
    (h₁ : ∀ x, ∃ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ),
      S μ P Q ∧ r x = (ssytRows P, ssytRows Q))
    (h₂ : ∀ (μ : YoungDiagram) (P Q : SemistandardYoungTableau μ), S μ P Q →
      ∃! x, r x = (ssytRows P, ssytRows Q)) :
    Nonempty (X ≃ {y : Σ μ : YoungDiagram,
      SemistandardYoungTableau μ × SemistandardYoungTableau μ // S y.1 y.2.1 y.2.2}) := by
  choose μ P Q hS hr using h₁
  let f : X → {y : Σ μ : YoungDiagram,
      SemistandardYoungTableau μ × SemistandardYoungTableau μ // S y.1 y.2.1 y.2.2} :=
    fun x => ⟨⟨μ x, (P x, Q x)⟩, hS x⟩
  have hrf : ∀ x, r x = (ssytRows (f x).1.2.1, ssytRows (f x).1.2.2) := hr
  refine ⟨Equiv.ofBijective f ⟨fun x x' hxx' => ?_, fun y => ?_⟩⟩
  · obtain ⟨_, -, huniq⟩ := h₂ (μ x) (P x) (Q x) (hS x)
    have hx' : r x' = (ssytRows (P x), ssytRows (Q x)) := by rw [hrf x', ← hxx']
    exact (huniq x (hr x)).trans (huniq x' hx').symm
  · obtain ⟨⟨ν, P', Q'⟩, hS'⟩ := y
    obtain ⟨x, hx, -⟩ := h₂ ν P' Q' hS'
    obtain ⟨hP, hQ⟩ := Prod.mk.inj ((hr x).symm.trans hx)
    exact ⟨x, Subtype.ext (sigma_pair_eq (ssytRows_injective _ _ hP)
      (ssytRows_injective _ _ hQ))⟩

/-- Counting pairs `(P, Q)` of tableaux of the same shape, subject to conditions `p` on `P` and
`q` on `Q`, where `p` forces the shape to have `n` cells: the count is
`∑_{λ ⊢ n} #{P : p} · #{Q : q}`. -/
theorem card_tableauPairs_eq_sum (n : ℕ)
    (p q : ∀ μ : YoungDiagram, SemistandardYoungTableau μ → Prop)
    (hp : ∀ μ T, p μ T → μ.cells.card = n)
    [Finite {y : Σ μ : YoungDiagram, SemistandardYoungTableau μ × SemistandardYoungTableau μ //
      p y.1 y.2.1 ∧ q y.1 y.2.2}] :
    Nat.card {y : Σ μ : YoungDiagram, SemistandardYoungTableau μ × SemistandardYoungTableau μ //
        p y.1 y.2.1 ∧ q y.1 y.2.2} =
      ∑ l : n.Partition, Nat.card {T : SemistandardYoungTableau (youngDiagramOf l) // p _ T} *
        Nat.card {T : SemistandardYoungTableau (youngDiagramOf l) // q _ T} := by
  let F : n.Partition → Type := fun l =>
    {T : SemistandardYoungTableau (youngDiagramOf l) // p _ T} ×
      {T : SemistandardYoungTableau (youngDiagramOf l) // q _ T}
  let φ : (Σ l, F l) →
      {y : Σ μ : YoungDiagram, SemistandardYoungTableau μ × SemistandardYoungTableau μ //
        p y.1 y.2.1 ∧ q y.1 y.2.2} :=
    fun z => ⟨⟨youngDiagramOf z.1, (z.2.1.1, z.2.2.1)⟩, z.2.1.2, z.2.2.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨l, ⟨T, hT⟩, ⟨T', hT'⟩⟩ ⟨l', ⟨S, hS⟩, ⟨S', hS'⟩⟩ h
      obtain ⟨hl, h⟩ := Sigma.mk.inj_iff.mp (congrArg Subtype.val h)
      obtain rfl : l = l' :=
        (bijOn_youngDiagramOf n).injOn (Set.mem_univ l) (Set.mem_univ l') hl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
      rfl
    · rintro ⟨⟨μ, T, T'⟩, hT, hT'⟩
      obtain ⟨l, -, rfl⟩ := (bijOn_youngDiagramOf n).surjOn (hp μ T hT)
      exact ⟨⟨l, ⟨T, hT⟩, ⟨T', hT'⟩⟩, rfl⟩
  let e := Equiv.ofBijective φ hφ
  have : Finite (Σ l, F l) := Finite.of_equiv _ e.symm
  have : ∀ l, Finite (F l) := fun l => Finite.of_injective (Sigma.mk (β := F) l) sigma_mk_injective
  rw [← Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun l _ => Nat.card_prod _ _

/-- An entry of an `ℕ`-matrix is at most its column sum. -/
theorem apply_le_colSums (A : ℕ × ℕ →₀ ℕ) (p : ℕ × ℕ) : A p ≤ colSums A p.2 := by
  conv_rhs => rw [colSums, ← Finsupp.single_add_erase p A]
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.single_eq_same]
  exact Nat.le_add_right _ _

/-- There are finitely many `ℕ`-matrices with given row and column sums. -/
instance finite_natMatrix (α β : ℕ →₀ ℕ) :
    Finite {A : ℕ × ℕ →₀ ℕ // rowSums A = α ∧ colSums A = β} := by
  let B : ℕ × ℕ →₀ ℕ := Finsupp.onFinset (α.support ×ˢ β.support) (fun p => α p.1 * β p.2)
    fun p hp => by
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hp
      exact Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr h1, Finsupp.mem_support_iff.mpr h2⟩
  have hB : {A : ℕ × ℕ →₀ ℕ | rowSums A = α ∧ colSums A = β} ⊆ Set.Iic B := by
    rintro A ⟨rfl, rfl⟩ p
    rw [Finsupp.onFinset_apply]
    exact (Nat.le_mul_self _).trans
      (Nat.mul_le_mul (apply_le_rowSums_apply A p) (apply_le_colSums A p))
  exact ((Set.finite_Iic B).subset hB).to_subtype

/-- The RSK bijection, counted: the `ℕ`-matrices with `row(A) = α`, `col(A) = β` correspond to
the pairs `(Q, P)` of tableaux of the same shape with `type(Q) = α`, `type(P) = β`
(`A ↦ (P, Q)` under RSK). -/
theorem nonempty_equiv_natMatrix_tableauPairs (α β : ℕ →₀ ℕ) :
    Nonempty ({A : ℕ × ℕ →₀ ℕ // rowSums A = α ∧ colSums A = β} ≃ {x : Σ μ : YoungDiagram,
      SemistandardYoungTableau μ × SemistandardYoungTableau μ //
        (∀ k, tabContent x.2.1 k = α k) ∧ ∀ k, tabContent x.2.2 k = β k}) := by
  refine nonempty_equiv_tableauPairs (fun A => (rsk A.1).swap)
    (fun _ Q P => (∀ k, tabContent Q k = α k) ∧ ∀ k, tabContent P k = β k) ?_ ?_
  · rintro ⟨A, hrow, hcol⟩
    obtain ⟨μ, P, Q, h⟩ := rsk_bijective.1 A
    obtain ⟨hP, hQ⟩ := tabContent_of_rsk_eq A P Q h
    refine ⟨μ, Q, P, ⟨fun k => ?_, fun k => ?_⟩, by simp [h]⟩
    · rw [hQ, hrow]
    · rw [hP, hcol]
  · rintro μ Q P ⟨hα, hβ⟩
    obtain ⟨A, hA, huniq⟩ := rsk_bijective.2 μ P Q
    obtain ⟨hP, hQ⟩ := tabContent_of_rsk_eq A P Q hA
    have hrow : rowSums A = α := Finsupp.ext fun i => by rw [← hQ, hα]
    have hcol : colSums A = β := Finsupp.ext fun j => by rw [← hP, hβ]
    exact ⟨⟨A, hrow, hcol⟩, by simp [hA], fun A' hA' => Subtype.ext (huniq A'.1
      (by simpa using congrArg Prod.swap hA'))⟩

/-- `N_{αβ} = ∑_{λ ⊢ n} K_{λα} K_{λβ}` for every weak composition `α` of `n` and every `β`. -/
theorem natMatrixCount_eq_sum_kostka_mul_kostka {n : ℕ} (α β : ℕ →₀ ℕ) (hα : α.degree = n) :
    natMatrixCount α β =
      ∑ l : n.Partition, kostka (youngDiagramOf l) α * kostka (youngDiagramOf l) β := by
  obtain ⟨e⟩ := nonempty_equiv_natMatrix_tableauPairs α β
  have := Finite.of_equiv _ e
  rw [natMatrixCount, Nat.card_congr e]
  exact card_tableauPairs_eq_sum n (fun _ T => ∀ k, tabContent T k = α k)
    (fun _ T => ∀ k, tabContent T k = β k)
    (fun _ T hT => (degree_eq_card_of_tabContent_eq T α hT).symm.trans hα)

/-- The coefficient of `x^α` in `s_λ` is `K_{λα}`. -/
theorem coeff_schurFun (R : Type*) [CommRing R] (lam : YoungDiagram) (α : ℕ →₀ ℕ) :
    coeff α (schurFun R lam) = kostka lam α :=
  rfl

/-- `h_{1ⁿ} = h_1ⁿ`. -/
theorem hsymmPartFun_onesPartition (R : Type*) [CommRing R] (n : ℕ) :
    hsymmPartFun R (onesPartition n) = hsymmFun R 1 ^ n := by
  rw [hsymmPartFun, onesPartition, Multiset.map_replicate, Multiset.prod_replicate]

/-- `K_{λ, 1ⁿ} = f^λ` for `λ ⊢ n`. -/
theorem kostka_partitionExp_onesPartition {n : ℕ} (l : n.Partition) :
    kostka (youngDiagramOf l) (partitionExp (onesPartition n)) = numSYT (youngDiagramOf l) := by
  rw [partitionExp_onesPartition, kostka, numSYT, StandardYoungTableau]
  simp only [IsStandardTableau, card_cells_youngDiagramOf l]

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

/-- The semistandard tableaux of shape `μ` and type `α`; there are `K_{μα}` of them. -/
abbrev TabOfType (μ : YoungDiagram) (α : ℕ →₀ ℕ) : Type :=
  {T : SemistandardYoungTableau μ // ∀ k, tabContent T k = α k}

/-- `K_{μα} = 0` unless `μ` has `|α|` cells. -/
theorem kostka_eq_zero_of_card_ne {μ : YoungDiagram} {α : ℕ →₀ ℕ}
    (h : μ.cells.card ≠ α.degree) : kostka μ α = 0 := by
  have : IsEmpty (TabOfType μ α) := ⟨fun T => h (degree_eq_card_of_tabContent_eq T.1 α T.2).symm⟩
  exact Nat.card_of_isEmpty

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries Finset

/-! ### Vanishing of coefficients outside the degree -/

/-- `K_{λα} = 0` for `λ ⊢ n` unless `|α| = n`. -/
theorem kostka_youngDiagramOf_eq_zero {n : ℕ} (l : n.Partition) {α : ℕ →₀ ℕ}
    (h : α.degree ≠ n) : kostka (youngDiagramOf l) α = 0 := by
  have : IsEmpty {T : SemistandardYoungTableau (youngDiagramOf l) //
      ∀ k, tabContent T k = α k} :=
    ⟨fun T => h ((degree_eq_card_of_tabContent_eq T.1 α T.2).trans
      (card_cells_youngDiagramOf l))⟩
  exact Nat.card_of_isEmpty

/-- `[x^α] h_μ = 0` for `μ ⊢ n` unless `|α| = n`. -/
theorem coeff_hsymmPartFun_eq_zero (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition)
    {α : ℕ →₀ ℕ} (h : α.degree ≠ n) : coeff α (hsymmPartFun R μ) = 0 := by
  have hmem := (Submodule.mem_inf.1 (hsymmPartFun_mem_symmetricFunctionsDeg R μ)).2
  have hfix : homogeneousComponent n (hsymmPartFun R μ) = hsymmPartFun R μ := hmem.symm
  rw [← hfix, coeff_homogeneousComponent, if_neg h]

/-! ### The Kostka matrix and the Gram matrix -/

variable (R : Type*) [CommRing R]

/-- The Kostka matrix on `Par(n)`: entry `(λ, μ)` is `K_{λμ}`, the coefficient of `x^μ` in
`s_λ`; that is, the transition matrix from the Schur functions to the monomial basis. -/
noncomputable abbrev kostkaMatrix (n : ℕ) : Matrix n.Partition n.Partition R :=
  monomialTransition R fun l : n.Partition => schurFun R (youngDiagramOf l)

/-- The Kostka matrix has determinant `1`: it is unitriangular for a linear extension of
dominance order. -/
theorem det_kostkaMatrix (n : ℕ) : (kostkaMatrix R n).det = 1 := by
  obtain ⟨r, hr, hmono⟩ := exists_injective_monotone_dominanceLE n
  obtain ⟨hzero, hone⟩ := kostka_lowerUnitriangular r hr hmono
  let : LinearOrder n.Partition :=
    LinearOrder.lift' (fun μ => OrderDual.toDual (r μ)) (OrderDual.toDual.injective.comp hr)
  have htri : (kostkaMatrix R n).IsUpperTriangular := fun i j hij => by
    simp only [kostkaMatrix, monomialTransition, coeff_schurFun, hzero i j hij, Nat.cast_zero]
  rw [Matrix.det_of_isUpperTriangular htri]
  exact prod_eq_one fun i _ => by simp [kostkaMatrix, monomialTransition, coeff_schurFun, hone i]

/-- The Gram matrix `N` of the scalar product in degree `n` is `Kᵀ K` (Corollary 7.12.3). -/
theorem hallGram_eq_transpose_mul (n : ℕ) :
    hallGram R n = (kostkaMatrix R n).transpose * kostkaMatrix R n := by
  ext lam μ
  change coeff (partitionExp lam) (hsymmPartFun R μ) = _
  rw [coeff_hsymmPartFun R μ _ (degree_partitionExp lam),
    natMatrixCount_eq_sum_kostka_mul_kostka _ _ (degree_partitionExp μ), Matrix.mul_apply]
  push_cast
  exact sum_congr rfl fun l _ => by
    simp [kostkaMatrix, monomialTransition, coeff_schurFun, mul_comm]

/-- The Gram matrix of the scalar product is invertible over every commutative ring. -/
theorem isUnit_det_hallGram (n : ℕ) : IsUnit (hallGram R n).det := by
  simp [hallGram_eq_transpose_mul, det_kostkaMatrix]

/-- The degree-`n` scalar product written out as a double sum. -/
theorem hallInnerDeg_apply (n : ℕ) (f g : MvPowerSeries ℕ R) :
    hallInnerDeg R n f g = ∑ lam : n.Partition, ∑ μ : n.Partition,
      coeff (partitionExp lam) f * (hallGram R n)⁻¹ lam μ * coeff (partitionExp μ) g := by
  simp only [hallInnerDeg, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- If the coefficients `[x^λ] f` vanish for all `λ ⊢ k`, `k ≠ n`, then `⟨f, g⟩ = ⟨f, g⟩ₙ`. -/
theorem hallInner_eq_hallInnerDeg (n : ℕ) {f : MvPowerSeries ℕ R} (g : MvPowerSeries ℕ R)
    (hf : ∀ k ≠ n, ∀ lam : k.Partition, coeff (partitionExp lam) f = 0) :
    hallInner R f g = hallInnerDeg R n f g := by
  refine finsum_eq_single _ n fun k hk => ?_
  rw [hallInnerDeg_apply]
  exact sum_eq_zero fun lam _ => sum_eq_zero fun μ _ => by simp [hf k hk lam]

/-- `K N⁻¹ Kᵀ = 1`. -/
theorem kostkaMatrix_mul_inv_hallGram_mul_transpose (n : ℕ) :
    kostkaMatrix R n * (hallGram R n)⁻¹ * (kostkaMatrix R n).transpose = 1 := by
  have hK : IsUnit (kostkaMatrix R n).det := by simp [det_kostkaMatrix]
  have hKt : IsUnit (kostkaMatrix R n).transpose.det := by simp [det_kostkaMatrix]
  rw [hallGram_eq_transpose_mul, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hK, Matrix.one_mul, Matrix.nonsing_inv_mul _ hKt]

end EnumerativeCombinatorics


namespace EnumerativeCombinatorics

open MvPowerSeries MvPowerSeries.WithPiTopology

/-- The coefficient of `x^α y^β` in `f(x) g(y)` is `[x^α]f · [x^β]g` (used in the proof of
Theorem 7.12.1, p. 322). -/
@[enumerative_combinatorics "lem_7_12_p322_coeff_xVars_mul_yVars"]
theorem coeff_sumFinsuppEquivProdFinsupp_symm_xVars_mul_yVars (R : Type*) [CommRing R]
    (f g : MvPowerSeries ℕ R) (α β : ℕ →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (xVars R f * yVars R g) =
      coeff α f * coeff β g :=
  by simpa using coeff_xVars_mul_yVars R f g (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β))

/-- The coefficient comparison in the proof of Theorem 7.12.1 (p. 322): for weak compositions
`α, β`, `N_{αβ}` is the number of pairs `(P, Q)` of semistandard tableaux of the same shape with
`type(P) = α` and `type(Q) = β`. -/
@[enumerative_combinatorics "lem_7_12_p322_numNMatrices_eq_card"]
theorem natMatrixCount_eq_card_tableauPairs (α β : ℕ →₀ ℕ) :
    (natMatrixCount α β : Cardinal) = Cardinal.mk {x : Σ μ : YoungDiagram,
      SemistandardYoungTableau μ × SemistandardYoungTableau μ //
        (∀ k, tabContent x.2.1 k = α k) ∧ ∀ k, tabContent x.2.2 k = β k} := by
  obtain ⟨e⟩ := nonempty_equiv_natMatrix_tableauPairs α β
  rw [natMatrixCount, Nat.cast_card]
  exact Cardinal.mk_congr e

/-- **Theorem 7.12.1** (p. 322), the Cauchy identity (7.44):
`∏_{i,j} (1 - x_i y_j)⁻¹ = ∑_λ s_λ(x) s_λ(y)`, the sum over all partitions `λ`, converging in the
product topology. It holds for every topology on `R` (each coefficient is a finite sum), in
particular the discrete one. -/
@[enumerative_combinatorics "thm_7_12_1"]
theorem hasSum_schurFun_mul_schurFun (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun l : Par => xVars R (schurFun R (youngDiagramOf l.2)) *
      yVars R (schurFun R (youngDiagramOf l.2))) (cauchyKernel R) := by
  rw [hasSum_iff_hasSum_coeff]
  intro d
  obtain ⟨⟨α, β⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  simp only [coeff_sumFinsuppEquivProdFinsupp_symm_xVars_mul_yVars]
  have hvanish : ∀ l ∉ Finset.univ.map (Function.Embedding.sigmaMk (β := Nat.Partition) α.degree),
      coeff α (schurFun R (youngDiagramOf l.2)) * coeff β (schurFun R (youngDiagramOf l.2)) =
        0 := by
    rintro ⟨n, l⟩ hl
    have hn : α.degree ≠ n := by
      rintro rfl
      exact hl (Finset.mem_map_of_mem _ (Finset.mem_univ l))
    change ((kostka (youngDiagramOf l) α : ℕ) : R) * _ = 0
    rw [kostka_youngDiagramOf_eq_zero l hn, Nat.cast_zero, zero_mul]
  have key : coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) (cauchyKernel R) =
      ∑ l ∈ Finset.univ.map (Function.Embedding.sigmaMk (β := Nat.Partition) α.degree),
        coeff α (schurFun R (youngDiagramOf l.2)) * coeff β (schurFun R (youngDiagramOf l.2)) := by
    change ((natMatrixCount _ _ : ℕ) : R) = _
    rw [Equiv.apply_symm_apply, Finset.sum_map,
      natMatrixCount_eq_sum_kostka_mul_kostka _ _ rfl, Nat.cast_sum]
    exact Finset.sum_congr rfl fun l _ => Nat.cast_mul _ _
  rw [key]
  exact hasSum_sum_of_ne_finset_zero hvanish

/-- **Corollary 7.12.2** (p. 322). The Schur functions are orthonormal:
`⟨s_λ, s_μ⟩ = δ_{λμ}` for all partitions `λ, μ`. -/
@[enumerative_combinatorics "cor_7_12_2"]
theorem hallInner_schurFun (R : Type*) [CommRing R] (l m : Par) :
    hallInner R (schurFun R (youngDiagramOf l.2)) (schurFun R (youngDiagramOf m.2)) =
      if l = m then 1 else 0 := by
  open Finset in
  obtain ⟨a, l⟩ := l
  obtain ⟨b, m⟩ := m
  have hcoeff : ∀ {c k : ℕ} (p : c.Partition) (lam : k.Partition), k ≠ c →
      coeff (partitionExp lam) (schurFun R (youngDiagramOf p)) = 0 := fun p lam hk => by
    change (kostka _ _ : R) = 0
    rw [kostka_youngDiagramOf_eq_zero p (by rwa [degree_partitionExp]), Nat.cast_zero]
  rw [hallInner_eq_hallInnerDeg R a _ fun k hk lam => hcoeff l lam hk, hallInnerDeg_apply]
  by_cases hab : a = b
  · subst hab
    have h := congrFun (congrFun (kostkaMatrix_mul_inv_hallGram_mul_transpose R a) l) m
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul] at h
    rw [sum_comm] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    rw [← Matrix.one_apply, ← h]
    rfl
  · rw [if_neg fun h => hab (Sigma.mk.inj_iff.1 h).1]
    exact sum_eq_zero fun lam _ => sum_eq_zero fun μ _ => by simp [hcoeff m μ hab]

/-- An integral orthogonal matrix is a signed permutation matrix (p. 323, "it is easy to see"):
if `Mᵗ M = 1` for a square integer matrix `M`, there are a permutation `σ` and signs `s j = ±1`
with `M i j = s j` if `i = σ j` and `M i j = 0` otherwise. -/
@[enumerative_combinatorics "lem_7_12_p323_integral_orthogonal"]
theorem exists_signed_perm_of_transpose_mul_self_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : M.transpose * M = 1) :
    ∃ (σ : Equiv.Perm ι) (s : ι → ℤ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i j, M i j = if i = σ j then s j else 0 := by
  open Finset in
  have hcol : ∀ j k, ∑ i, M i j * M i k = if j = k then 1 else 0 := fun j k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hM j) k
  have hsq : ∀ x : ℤ, x ≠ 0 → 1 ≤ x * x := fun x hx => by
    rcases lt_or_gt_of_ne hx with h | h <;> nlinarith
  -- every column has a nonzero entry, in row `τ j`
  have hex : ∀ j, ∃ i, M i j ≠ 0 := fun j => by
    by_contra! h
    simpa [h] using hcol j j
  choose τ hτ using hex
  -- and it is the only nonzero entry of the column, as `∑ᵢ M i j ^ 2 = 1`
  have hzero : ∀ i j, i ≠ τ j → M i j = 0 := fun i j hij => by
    by_contra h
    have h1 := hcol j j
    rw [if_pos rfl] at h1
    have h2 : M i j * M i j + M (τ j) j * M (τ j) j ≤ ∑ i', M i' j * M i' j := by
      rw [← sum_pair (f := fun i' => M i' j * M i' j) hij]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => mul_self_nonneg _
    linarith [hsq _ h, hsq _ (hτ j)]
  -- distinct columns are orthogonal, so their nonzero entries lie in distinct rows
  have hinj : Function.Injective τ := fun j k hjk => by
    by_contra hne
    have h := hcol j k
    rw [if_neg hne, sum_eq_single (τ j) (fun b _ hb => by rw [hzero b j hb, zero_mul])
      (by simp)] at h
    exact mul_ne_zero (hτ j) (hjk ▸ hτ k) h
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj), fun j => M (τ j) j,
    fun j => ?_, fun i j => ?_⟩
  · have h := hcol j j
    rw [if_pos rfl, sum_eq_single (τ j) (fun b _ hb => by rw [hzero b j hb, zero_mul])
      (by simp)] at h
    exact mul_self_eq_one_iff.1 h
  · change M i j = if i = τ j then M (τ j) j else 0
    split_ifs with h
    · rw [h]
    · exact hzero i j h

/-- **Corollary 7.12.3**, first equality (p. 323). For `μ, ν ⊢ n`,
`∑_{λ ⊢ n} K_{λμ} K_{λν} = N_{μν}`. -/
@[enumerative_combinatorics "cor_7_12_3a"]
theorem sum_kostka_mul_kostka_eq_natMatrixCount {n : ℕ} (μ ν : n.Partition) :
    ∑ l : n.Partition, kostka (youngDiagramOf l) (partitionExp μ) *
        kostka (youngDiagramOf l) (partitionExp ν) =
      natMatrixCount (partitionExp μ) (partitionExp ν) :=
  (natMatrixCount_eq_sum_kostka_mul_kostka _ _ (degree_partitionExp μ)).symm

/-- **Corollary 7.12.3**, second equality (p. 323). For `μ, ν ⊢ n`,
`∑_{λ ⊢ n} K_{λμ} K_{λν} = ⟨h_μ, h_ν⟩`. -/
@[enumerative_combinatorics "cor_7_12_3b"]
theorem sum_kostka_mul_kostka_eq_hallInner (R : Type*) [CommRing R] {n : ℕ} (μ ν : n.Partition) :
    ((∑ l : n.Partition, kostka (youngDiagramOf l) (partitionExp μ) *
        kostka (youngDiagramOf l) (partitionExp ν) : ℕ) : R) =
      hallInner R (hsymmPartFun R μ) (hsymmPartFun R ν) := by
  open Finset in
  rw [hallInner_eq_hallInnerDeg R n _ fun k hk lam =>
    coeff_hsymmPartFun_eq_zero R μ (by rwa [degree_partitionExp]), hallInnerDeg_apply]
  have h : ((hallGram R n).transpose * ((hallGram R n)⁻¹ * hallGram R n)) μ ν =
      hallGram R n ν μ := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_det_hallGram R n), Matrix.mul_one, Matrix.transpose_apply]
  rw [← Matrix.mul_assoc] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul] at h
  rw [sum_comm] at h
  change _ = ∑ lam, ∑ ρ, hallGram R n lam μ * (hallGram R n)⁻¹ lam ρ * hallGram R n ρ ν
  rw [h, hallGram_eq_transpose_mul, Matrix.mul_apply]
  push_cast
  exact sum_congr rfl fun l _ => by
    simp [kostkaMatrix, monomialTransition, coeff_schurFun, mul_comm]

/-- **Corollary 7.12.4** (p. 323), (7.46). For `μ ⊢ n`, `h_μ = ∑_{λ ⊢ n} K_{λμ} s_λ`; in other
words the transition matrix `M(h, s)` is the transpose of `M(s, m)`. -/
@[enumerative_combinatorics "cor_7_12_4"]
theorem hsymmPartFun_eq_sum_kostka_smul_schurFun (R : Type*) [CommRing R] {n : ℕ}
    (μ : n.Partition) :
    hsymmPartFun R μ =
      ∑ l : n.Partition, (kostka (youngDiagramOf l) (partitionExp μ) : R) •
        schurFun R (youngDiagramOf l) := by
  ext α
  simp only [map_sum, LinearMap.map_smul, coeff_schurFun, smul_eq_mul]
  by_cases hα : α.degree = n
  · rw [coeff_hsymmPartFun R μ α hα,
      natMatrixCount_eq_sum_kostka_mul_kostka _ α (degree_partitionExp μ)]
    push_cast
    rfl
  · have hmem : hsymmPartFun R μ = homogeneousComponent n (hsymmPartFun R μ) :=
      (hsymmPartFun_mem_symmetricFunctionsDeg R μ).2
    rw [hmem, coeff_homogeneousComponent, if_neg hα]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    have hK : kostka (youngDiagramOf l) α = 0 := by
      refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨T, hT⟩ => hα ?_⟩)
      exact (degree_eq_card_of_tabContent_eq T α hT).trans (card_cells_youngDiagramOf l)
    rw [hK, Nat.cast_zero, mul_zero]

/-- **Corollary 7.12.5** (p. 324), (7.47). `h_1ⁿ = ∑_{λ ⊢ n} f^λ s_λ`. -/
@[enumerative_combinatorics "cor_7_12_5"]
theorem hsymmFun_one_pow_eq_sum_numSYT_smul_schurFun (R : Type*) [CommRing R] (n : ℕ) :
    hsymmFun R 1 ^ n =
      ∑ l : n.Partition, (numSYT (youngDiagramOf l) : R) • schurFun R (youngDiagramOf l) := by
  rw [← hsymmPartFun_onesPartition, hsymmPartFun_eq_sum_kostka_smul_schurFun]
  simp only [kostka_partitionExp_onesPartition]

/-- **Corollary 7.12.6** (p. 324), also (7.43) (p. 321). `∑_{λ ⊢ n} (f^λ)² = n!`. -/
@[enumerative_combinatorics "cor_7_12_6"]
theorem sum_numSYT_sq_eq_factorial (n : ℕ) :
    ∑ l : n.Partition, numSYT (youngDiagramOf l) ^ 2 = n.factorial := by
  obtain ⟨e⟩ := nonempty_equiv_tableauPairs (fun w : Equiv.Perm (Fin n) => rsk (permNatMatrix w))
    (fun μ P Q => (μ.cells.card = n ∧ IsStandardTableau P) ∧ IsStandardTableau Q)
    (fun w => by
      obtain ⟨μ, P, Q, hμ, hP, hQ, h⟩ := (rsk_permNatMatrix n).1 w
      exact ⟨μ, P, Q, ⟨⟨hμ, hP⟩, hQ⟩, h⟩)
    (fun μ P Q h => (rsk_permNatMatrix n).2 μ P Q h.1.1 h.1.2 h.2)
  have := Finite.of_equiv _ e
  have hcard := Nat.card_congr e
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin,
    card_tableauPairs_eq_sum n (fun μ P => μ.cells.card = n ∧ IsStandardTableau P)
      (fun _ Q => IsStandardTableau Q) (fun _ _ h => h.1)] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq, numSYT, Nat.card_congr (Equiv.subtypeEquivRight fun T =>
    and_iff_right (card_cells_youngDiagramOf l))]

end EnumerativeCombinatorics
