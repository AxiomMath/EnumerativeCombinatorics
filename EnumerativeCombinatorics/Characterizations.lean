/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Characterizations of the definitions

For each definition of Stanley, *Enumerative Combinatorics*, that the formal challenge states by a
characterization rather than by its defining equation, the characterization, proved by unfolding
the definition in `EnumerativeCombinatorics.Definitions`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

section

open Finset
variable {n : ℕ}

/-- **Definition 1.4.10**: `f : [n] → β` is `w`-compatible exactly when
`f(w_1) ≥ f(w_2) ≥ ⋯ ≥ f(w_n)` and `f(w_i) > f(w_{i+1})` whenever `w_i > w_{i+1}`. -/
theorem isCompatible_iff {β : Type*} [LinearOrder β] (w : Equiv.Perm (Fin n)) (f : Fin n → β) :
    IsCompatible w f ↔ (∀ i j : Fin n, j.val = i.val + 1 → f (w j) ≤ f (w i)) ∧
      ∀ i j : Fin n, j.val = i.val + 1 → w j < w i → f (w j) < f (w i) :=
  Iff.rfl

end

section

variable {α : Type*} [PartialOrder α]

/-- **Definition 3.14.1**: an edge labeling `λ` is an R-labeling iff every interval `[s, t]` has a
unique saturated chain `s = t₀ ⋖ t₁ ⋖ ⋯ ⋖ t_ℓ = t` with weakly increasing labels. -/
theorem isRLabeling_iff (lab : α → α → ℤ) :
    IsRLabeling lab ↔ ∀ s t : α, s ≤ t → ∃! l : List α, l.head? = some s ∧
      l.getLast? = some t ∧ l.IsChain (· ⋖ ·) ∧ (labelWord lab l).IsChain (· ≤ ·) :=
  Iff.rfl

/-- **Definition 3.15.1**: `σ : P → ℕ` is a `(P,ω)`-partition iff `s ≤ t ⇒ σ(s) ≥ σ(t)`, and
`s < t`, `ω(s) > ω(t) ⇒ σ(s) > σ(t)`. -/
theorem isPOmegaPartition_iff {p : ℕ} (ω : α ≃ Fin p) (σ : α → ℕ) :
    IsPOmegaPartition ω σ ↔ Antitone σ ∧ ∀ s t, s < t → ω t < ω s → σ t < σ s :=
  Iff.rfl

end

/-- **Definition 3.9.1**: the Möbius algebra `A(L, K)` is the monoid algebra over `K` of the
monoid `(L, ⊓, ⊤)`. -/
theorem moebiusAlgebra_def (L K : Type*) [Lattice L] [OrderTop L] [CommRing K] :
    MoebiusAlgebra L K = MonoidAlgebra K (MeetMonoid L) :=
  rfl

/-- **Definition 3.18.2**: `P` is a binomial poset with factorial function `B` iff it contains an
infinite chain, every interval `[s,t]` is graded of rank `ℓ(s,t)`, and every interval of length
`n` has exactly `B(n)` maximal chains. -/
theorem isBinomialPoset_iff (α : Type*) [PartialOrder α] [LocallyFiniteOrder α] [OrderBot α]
    (B : ℕ → ℕ) :
    IsBinomialPoset α B ↔ (∃ C : Set α, IsChain (· ≤ ·) C ∧ C.Infinite) ∧
      (∀ s t : α, s ≤ t → IsGradedOfRank (Set.Icc s t) (intervalLength s t)) ∧
        ∀ s t : α, s ≤ t → numMaxChains (Set.Icc s t) = B (intervalLength s t) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **Definition 3.21.1**: `P` is `r`-differential iff `r > 0`, `P` is graded, every `t` is
covered by exactly `r` more elements than it covers, and any two distinct elements cover as many
elements as cover both of them. -/
theorem isDifferential_iff (α : Type*) [PartialOrder α] [OrderBot α] [LocallyFiniteOrder α]
    (r : ℕ) :
    IsDifferential α r ↔ 0 < r ∧ IsGraded α ∧
      (∀ t : α, {u | t ⋖ u}.encard = {s | s ⋖ t}.encard + r) ∧
        ∀ s t : α, s ≠ t → {u | u ⋖ s ∧ u ⋖ t}.encard = {u | s ⋖ u ∧ t ⋖ u}.encard :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

section

universe u
open Finset

/-- **Definition 5.5.1**: `Q₁, Q₂, …` is an exponential structure iff for every `n ≥ 1`: `Q n` has
a greatest element; every maximal chain of `Q n` has `n` elements; every upper interval `[π, t]`
(`t` greatest) is isomorphic to some `Π_k`; and for every minimal `ρ ≤ π` there are positive
`b₁, …, b_m` with `∑ bⱼ = n`, `[ρ, π] ≅ ∏ Π_{bⱼ}` and `Λ_π ≅ ∏ Q_{bⱼ}`. -/
theorem isExponentialStructure_iff (Q : ℕ → Type u) [∀ n, PartialOrder (Q n)] :
    IsExponentialStructure Q ↔
      (∀ n, 0 < n → ∃ t : Q n, ∀ x, x ≤ t) ∧
      (∀ n, 0 < n → ∀ c : Set (Q n), IsMaxChain (· ≤ ·) c → c.ncard = n) ∧
      (∀ n, 0 < n → ∀ π t : Q n, (∀ x, x ≤ t) →
        ∃ k, Nonempty (Set.Icc π t ≃o SetPartitionLattice k)) ∧
      ∀ n, 0 < n → ∀ π ρ : Q n, IsMin ρ → ρ ≤ π →
        ∃ (m : ℕ) (b : Fin m → ℕ), (∀ j, 0 < b j) ∧ ∑ j, b j = n ∧
          Nonempty (Set.Icc ρ π ≃o ((j : Fin m) → SetPartitionLattice (b j))) ∧
          Nonempty (Set.Iic π ≃o ((j : Fin m) → Q (b j))) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end

section

open PowerSeries Polynomial

/-- **Definition 6.1.1**: the degree of `η` is the least positive `d` such that some nonzero
`P ∈ K[x][y]` of degree at most `d` in `y` has `P(x, η) = 0` (`0` if there is none). -/
theorem algebraicDegree_def {K : Type*} [Field K] (η : K⟦X⟧) :
    algebraicDegree η =
      sInf {d : ℕ | 0 < d ∧ ∃ P : K[X][X], P ≠ 0 ∧ P.natDegree ≤ d ∧ aeval η P = 0} :=
  rfl

end

section

open Matrix

/-- **Definition 6.5.1**: a formal series `S ∈ K⟨⟨X⟩⟩` in the alphabet `X` is a function
`S : X* → K` on the free monoid, `S = ∑_{w ∈ X*} ⟨S, w⟩ w`. -/
theorem ncPowerSeries_def (X K : Type*) : NCPowerSeries X K = (FreeMonoid X → K) :=
  rfl

/-- **Definition 6.5.2(a)**: the polynomials `K⟨X⟩` are the series with finitely many nonzero
coefficients. -/
theorem mem_polynomials_iff {X K : Type*} [CommRing K] (S : NCPowerSeries X K) :
    S ∈ NCPowerSeries.polynomials ↔ {w | NCPowerSeries.coeff w S ≠ 0}.Finite :=
  Iff.rfl

/-- **Definition 6.5.2(b)**: `S` is rational iff it lies in the smallest subalgebra `K_rat⟨⟨X⟩⟩`
of `K⟨⟨X⟩⟩` that contains `K⟨X⟩` and contains `S⁻¹` whenever it contains `S` and `S⁻¹` exists. -/
theorem NCPowerSeries.isRational_iff {X K : Type*} [CommRing K] (S : NCPowerSeries X K) :
    S.IsRational ↔
      S ∈ sInf {A : Subalgebra K (NCPowerSeries X K) | NCPowerSeries.polynomials ≤ A ∧
        ∀ T ∈ A, ∀ h : IsUnit T, ((h.unit⁻¹ : (NCPowerSeries X K)ˣ) : NCPowerSeries X K) ∈ A} :=
  Iff.rfl

/-- **Definition 6.5.3** (6.41): `S` is recognizable iff for some `n ≥ 1` there are a monoid
homomorphism `μ : X* → K^{n × n}`, a row vector `λ` and a column vector `γ` with
`⟨S, w⟩ = λ μ(w) γ` for every nonempty word `w`. -/
theorem NCPowerSeries.isRecognizable_iff {X K : Type*} [CommRing K] (S : NCPowerSeries X K) :
    S.IsRecognizable ↔
      ∃ (n : ℕ) (_ : 0 < n) (μ : FreeMonoid X →* Matrix (Fin n) (Fin n) K) (l g : Fin n → K),
        ∀ w, w ≠ 1 → NCPowerSeries.coeff w S = l ⬝ᵥ (μ w *ᵥ g) :=
  Iff.rfl

/-- **Definition 6.6.1**: the system `zᵢ = pᵢ`, `pᵢ ∈ K⟨X ∪ Z⟩`, is proper iff no `pᵢ` has a
constant term or a term `zⱼ`. -/
theorem isProperAlgebraicSystem_iff {X K ι : Type*} [CommRing K]
    (p : ι → MonoidAlgebra K (FreeMonoid (X ⊕ ι))) :
    IsProperAlgebraicSystem p ↔
      ∀ i, (p i).coeff 1 = 0 ∧ ∀ j, (p i).coeff (FreeMonoid.of (Sum.inr j)) = 0 :=
  Iff.rfl

/-- **Definition 6.6.4(a)**: `S ∈ K⟨⟨X⟩⟩` is algebraic iff `S - ⟨S, 1⟩` is a component of the
solution of a proper algebraic system `z₁ = p₁, …, zₙ = pₙ`. -/
theorem isAlgebraicNC_iff {X K : Type*} [CommRing K] (S : NCPowerSeries X K) :
    IsAlgebraicNC S ↔
      ∃ (n : ℕ) (p : Fin n → MonoidAlgebra K (FreeMonoid (X ⊕ Fin n)))
        (R : Fin n → NCPowerSeries X K) (i : Fin n), IsProperAlgebraicSystem p ∧
          IsAlgSystemSolution p R ∧
            R i = S - algebraMap K (NCPowerSeries X K) (NCPowerSeries.constantCoeff S) :=
  Iff.rfl

/-- **Definition 6.6.4(b)**: a language `L ⊆ X*` is rational (resp. algebraic) iff it is the
support `{w : ⟨S, w⟩ ≠ 0}` of a rational (resp. algebraic) series `S` over `K`. -/
theorem isRationalLanguage_iff_and_isAlgebraicLanguage_iff {X : Type*} (K : Type*) [CommRing K] :
    (∀ L : Language X, IsRationalLanguage K L ↔ ∃ S : NCPowerSeries X K, S.IsRational ∧
      ({l | NCPowerSeries.coeff (FreeMonoid.ofList l) S ≠ 0} : Language X) = L) ∧
    ∀ L : Language X, IsAlgebraicLanguage K L ↔ ∃ S : NCPowerSeries X K, IsAlgebraicNC S ∧
      ({l | NCPowerSeries.coeff (FreeMonoid.ofList l) S ≠ 0} : Language X) = L :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end

section

/-- **Definition 7.8.1**: a specialization of `Λ = Λ_ℚ` in a commutative `ℚ`-algebra `A` is a
`ℚ`-algebra homomorphism `Λ → A`. -/
theorem specialization_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    Specialization A = (symmetricFunctions ℚ →ₐ[ℚ] A) :=
  rfl

/-- **Definition 7.10.1**: the Schur function `s_λ = ∑_T x^T` and the skew Schur function
`s_{λ/μ} = ∑_T x^T`, over the SSYT `T` of shape `λ` (resp. `λ/μ`): the coefficient of `x^α` is
the Kostka number `K_{λα}` (resp. `K_{λ/μ,α}`), the number of such `T` of type `α`. -/
theorem coeff_schurFun_and_coeff_skewSchurFun (R : Type*) [CommRing R] :
    (∀ (lam : YoungDiagram) (α : ℕ →₀ ℕ),
      MvPowerSeries.coeff α (schurFun R lam) = (kostka lam α : R)) ∧
    ∀ (lam μ : YoungDiagram) (α : ℕ →₀ ℕ),
      MvPowerSeries.coeff α (skewSchurFun R lam μ) = (skewKostka lam μ α : R) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- **Definition 7.24.1**: for a finite set `K` of permutations of `S`, the augmented cycle
indicator is `Z̃_K = ∑_{w ∈ K} p_{ρ(w)}` and the cycle indicator is `Z_K = (1/#K) Z̃_K`. -/
theorem augCycleIndicator_eq_and_cycleIndicatorOf_eq {S : Type*} [Fintype S] [DecidableEq S]
    (R : Type*) [CommRing R] (K : Finset (Equiv.Perm S)) :
    augCycleIndicator R K = ∑ w ∈ K, psumPartFun R w.partition ∧
      cycleIndicatorOf K = (K.card : ℚ)⁻¹ • augCycleIndicator ℚ K :=
  ⟨rfl, rfl⟩

end

section

/-- **Definition A1.1.3** (p. 414): `v` is obtained from `u` by a Knuth transformation when one
of the two elementary Knuth moves `bca → bac`, `acb → cab` (`a < b < c`) takes `u` to `v` or `v`
to `u`. -/
theorem isKnuthTransformation_iff_knuthMove_or (u v : List ℕ) :
    IsKnuthTransformation u v ↔ KnuthMove u v ∨ KnuthMove v u :=
  Iff.rfl

/-- **Definition A1.1.5** (p. 415): the reading word of a (skew) tableau is its entries, the rows
concatenated from the bottom row to the top row, each row read from left to right. -/
theorem SkewFilling.readingWord_def (F : SkewFilling) :
    F.readingWord = (List.range (F.cells.sup Prod.fst + 1)).reverse.flatMap fun i =>
      ((List.range (F.cells.sup Prod.snd + 1)).filter fun j => decide ((i, j) ∈ F.cells)).map
        fun j => F.entry (i, j) :=
  rfl

/-- **Definition A1.2.1** (pp. 419-420): a box `b ∉ S` is marked `•` (resp. `∘`) for the skew
shape `S` when its lower or right (resp. upper or left) edge is shared with a box of `S` and
`{b} ∪ S` is a skew shape. -/
theorem isInnerBox_iff_and_isOuterBox_iff :
    (∀ (S : Finset (ℕ × ℕ)) (b : ℕ × ℕ), IsInnerBox S b ↔
      b ∉ S ∧ ((b.1 + 1, b.2) ∈ S ∨ (b.1, b.2 + 1) ∈ S) ∧ IsSkewShape (insert b S)) ∧
    ∀ (S : Finset (ℕ × ℕ)) (b : ℕ × ℕ), IsOuterBox S b ↔
      b ∉ S ∧ ((0 < b.1 ∧ (b.1 - 1, b.2) ∈ S) ∨ (0 < b.2 ∧ (b.1, b.2 - 1) ∈ S)) ∧
        IsSkewShape (insert b S) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **Definition A1.2.2** (p. 420): jeu de taquin equivalence is the reflexive-transitive closure
of a single jeu de taquin slide into a box marked `•` or `∘`. -/
theorem jdtEquiv_def : JdtEquiv = Relation.ReflTransGen IsJdtSlide :=
  rfl

/-- **Definition A1.2.8** (pp. 425-426): `Δ Q` removes the box `(0, 0)` of `Q`, decreases the
other entries by `1` and slides into `(0, 0)`; `evac Q` is the tableau encoded by the chain of
shapes `∅, Δ^{n-1}(Q), …, Δ(Q), Q` (`n` the number of cells of `Q`). -/
theorem delta_eq_and_evac_eq :
    (∀ Q : SkewFilling,
      delta Q = jdtSlide (SkewFilling.mk' (Q.cells.erase (0, 0)) fun c => Q.entry c - 1) (0, 0)) ∧
    ∀ Q : SkewFilling,
      evac Q = ofChain (fun k => (delta^[Q.cells.card - k] Q).cells) Q.cells.card :=
  ⟨fun _ => rfl, fun _ => rfl⟩

open Finset in
/-- **Definition A1.3.5** (p. 433): the standardization `st(L)` of a semistandard tableau `L` of
shape `λ/μ` puts in each cell `c` of `λ/μ` the number of cells `d` of `λ/μ` with
`(L d, column of d) < (L c, column of c)` lexicographically, and `0` off `λ/μ`. -/
theorem SkewSemistandardYoungTableau.standardization_apply {lam mu : YoungDiagram}
    (L : SkewSemistandardYoungTableau lam mu) (i j : ℕ) :
    L.standardization i j = if (i, j) ∈ lam.cells \ mu.cells then
      #{d ∈ lam.cells \ mu.cells | L.stdKey d < L.stdKey (i, j)} else 0 :=
  rfl

open Finset in
/-- **Definition A1.3.10** (pp. 436-437): a Berenstein-Zelevinsky pattern of type `(r, l, m, n)`
is an integer array `y_{ijk}` (`i, j, k < r`, `i + j + k = r`) whose sums along the interior lines
`i = c`, `j = c`, `k = c` (`1 ≤ c < r`) are `l_{r-c}`, `m_{r-c}`, `n_{r-c}`, with every partial
sum along these lines nonnegative. -/
theorem isBZPattern_iff (r : ℕ) (l m n : ℕ → ℕ)
    (y : {x : ℕ × ℕ × ℕ // x.1 < r ∧ x.2.1 < r ∧ x.2.2 < r ∧ x.1 + x.2.1 + x.2.2 = r} → ℤ) :
    IsBZPattern r l m n y ↔ ∀ c, 1 ≤ c → c < r →
      (∑ t ∈ range (r - c + 1), bzAt y c (r - c - t) t = l (r - c) ∧
        ∀ s ≤ r - c, 0 ≤ ∑ t ∈ range (s + 1), bzAt y c (r - c - t) t) ∧
      (∑ t ∈ range (r - c + 1), bzAt y t c (r - c - t) = m (r - c) ∧
        ∀ s ≤ r - c, 0 ≤ ∑ t ∈ range (s + 1), bzAt y t c (r - c - t)) ∧
      (∑ t ∈ range (r - c + 1), bzAt y (r - c - t) t c = n (r - c) ∧
        ∀ s ≤ r - c, 0 ≤ ∑ t ∈ range (s + 1), bzAt y (r - c - t) t c) :=
  Iff.rfl

/-- **Definition A2.6** (p. 447): the coefficient of `x^d` in the plethysm `g[f]` is the sum over
the degrees `k` of its coefficient in `∑_{λ ⊢ k} c_λ p_λ[f]`, `c_λ` the coordinates of the
degree-`k` part of `g` in the power-sum basis. -/
theorem coeff_plethysm (g f : MvPowerSeries ℕ ℚ) (d : ℕ →₀ ℕ) :
    MvPowerSeries.coeff d (plethysm g f) = ∑ᶠ k : ℕ, MvPowerSeries.coeff d (plethysmDeg k g f) :=
  rfl

end

end EnumerativeCombinatorics
