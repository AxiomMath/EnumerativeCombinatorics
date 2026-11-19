/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.NoncommutativeSeries.Inverse

/-!
# Recognizable series (Definition 6.5.3)

Section 6.5 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 197-198 and
202: recognizability does not depend on the constant term; a recognizable series is a corner
entry `μ'(w)_{1,m+1}` of a matrix representation (the second NOTE after Definition 6.5.3, (6.42),
in corrected form: as printed, with the same size `n`, it is false); and the four facts of the
proof of Theorem 6.5.7: letters are recognizable, and recognizable series are closed under linear
combinations, products and inverses. Hence every rational series is recognizable, over any
alphabet.

* Basic facts: adding a constant does not change the coefficients at nonempty words, and a
  recognizable series is a corner entry of a matrix representation.
* Linear combinations (fact (ii)): the zero series is recognizable, and the block-diagonal sum of
  two matrix representations computes the sum of the two series they represent.
* Products (fact (iii)): the factorizations of `x w`, representations indexed by an arbitrary
  finite type, and the block upper-triangular representation whose corner computes a product.
* Inverses (fact (iv)): if `⟨S, w⟩ = λ μ(w) γ` for `w ≠ 1` and `⟨S, 1⟩ = α ≠ 0`, then `S⁻¹` is
  the corner entry of an explicit matrix representation of size `n + 1`, built from `μ(x)`
  sandwiched between the matrices `[I; -α⁻¹λ]` and `[I, γ]`.
* Coefficients of products with a letter: the coefficients of `S - T` and of `S * x` for a letter
  `x`, and the decomposition of a nonempty word as `w' y`: the computations behind the system
  (6.48) satisfied by the row series of a matrix representation (p. 202).
-/

@[expose] public section

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Matrix

variable {X : Type*} {K : Type*} [CommRing K]

/-- A constant series has zero coefficient at every nonempty word. -/
theorem coeff_algebraMap_of_ne_one (c : K) {w : FreeMonoid X} (hw : w ≠ 1) :
    coeff w (algebraMap K (NCPowerSeries X K) c) = 0 := by
  classical
  rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one, if_neg hw, mul_zero]

/-- Adding a constant to a series does not change its coefficients at nonempty words. -/
theorem coeff_add_algebraMap_of_ne_one (S : NCPowerSeries X K) (c : K) {w : FreeMonoid X}
    (hw : w ≠ 1) : coeff w (S + algebraMap K (NCPowerSeries X K) c) = coeff w S := by
  rw [coeff_add, coeff_algebraMap_of_ne_one c hw, add_zero]

/-- The `(n + 2) × n` matrix with rows `l`, the identity rows, and a zero row. -/
def cornerLeft {n : ℕ} (l : Fin n → K) : Matrix (Fin (n + 1 + 1)) (Fin n) K :=
  Fin.cons l (Fin.snoc (α := fun _ => Fin n → K) (fun i => Pi.single i 1) 0)

/-- The `n × (n + 2)` matrix with columns `0`, the identity columns, and `g`. -/
def cornerRight {n : ℕ} (g : Fin n → K) : Matrix (Fin n) (Fin (n + 1 + 1)) K :=
  fun i => Fin.cons 0 (Fin.snoc (α := fun _ => K) (Pi.single i 1) (g i))

/-- The product `cornerRight g * cornerLeft l` is the identity matrix. -/
theorem cornerRight_mul_cornerLeft {n : ℕ} (l g : Fin n → K) :
    cornerRight g * cornerLeft l = 1 := by
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [cornerRight, cornerLeft, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The top-right entry of `cornerLeft l * M * cornerRight g` is `l ⬝ᵥ (M *ᵥ g)`. -/
theorem cornerLeft_mul_mul_cornerRight_apply {n : ℕ} (l g : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) :
    (cornerLeft l * M * cornerRight g) 0 (Fin.last (n + 1)) = l ⬝ᵥ (M *ᵥ g) := by
  rw [dotProduct_mulVec]
  simp only [Matrix.mul_apply, dotProduct, vecMul]
  simp [cornerLeft, cornerRight]

/-- A recognizable series has, for some `m ≥ 1`, a monoid morphism `μ` into `(m + 1) × (m + 1)`
matrices such that the coefficient of every nonempty word `w` is the top-right entry of `μ w`. -/
theorem exists_corner_of_isRecognizable {S : NCPowerSeries X K} (hS : IsRecognizable S) :
    ∃ (m : ℕ), 1 ≤ m ∧ ∃ (μ : FreeMonoid X →* Matrix (Fin (m + 1)) (Fin (m + 1)) K),
      ∀ w, w ≠ 1 → coeff w S = μ w 0 (Fin.last m) := by
  classical
  obtain ⟨n, -, μ, l, g, h⟩ := hS
  let μ' : FreeMonoid X →* Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) K :=
    { toFun := fun w => if w = 1 then 1 else cornerLeft l * μ w * cornerRight g
      map_one' := if_pos rfl
      map_mul' := fun u v => by
        by_cases hu : u = 1
        · simp [hu]
        by_cases hv : v = 1
        · simp [hv]
        rw [if_neg (fun h => hu (mul_eq_one'.mp h).1), if_neg hu, if_neg hv, map_mul]
        calc cornerLeft l * (μ u * μ v) * cornerRight g
            = cornerLeft l * μ u * (cornerRight g * cornerLeft l) * μ v * cornerRight g := by
              simp [cornerRight_mul_cornerLeft, Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc] }
  refine ⟨n + 1, by omega, μ', fun w hw => ?_⟩
  change _ = (if w = 1 then 1 else cornerLeft l * μ w * cornerRight g) 0 (Fin.last (n + 1))
  rw [if_neg hw, cornerLeft_mul_mul_cornerRight_apply, h w hw]

/-- A recognizable series has a representation `(n, μ, λ, γ)` with `λ ⬝ γ = 0`. -/
theorem IsRecognizable.exists_dotProduct_eq_zero {S : NCPowerSeries X K}
    (hS : IsRecognizable S) :
    ∃ (n : ℕ) (_ : 0 < n) (μ : FreeMonoid X →* Matrix (Fin n) (Fin n) K) (l g : Fin n → K),
      l ⬝ᵥ g = 0 ∧ ∀ w, w ≠ 1 → coeff w S = l ⬝ᵥ (μ w *ᵥ g) := by
  obtain ⟨m, hm, μ, h⟩ := exists_corner_of_isRecognizable hS
  refine ⟨m + 1, by omega, μ, Pi.single 0 1, Pi.single (Fin.last m) 1, ?_,
    fun w hw => by simp [h w hw]⟩
  simp [Pi.single_apply, Fin.ext_iff]
  omega

end NCPowerSeries

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Matrix

variable {X : Type*} {K : Type*} [CommRing K]

/-- The block-diagonal sum `w ↦ μ₁(w) ⊕ μ₂(w)` of two matrix representations of `X*`, indexed by
`Fin (n₁ + n₂)`. -/
def blockDiagHom {n₁ n₂ : ℕ} (μ₁ : FreeMonoid X →* Matrix (Fin n₁) (Fin n₁) K)
    (μ₂ : FreeMonoid X →* Matrix (Fin n₂) (Fin n₂) K) :
    FreeMonoid X →* Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K where
  toFun w := (fromBlocks (μ₁ w) 0 0 (μ₂ w)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  map_one' := by simp [fromBlocks_one]
  map_mul' u v := by
    rw [map_mul, map_mul, submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, fromBlocks_multiply]
    simp

/-- For the block-diagonal sum, `(l₁, l₂) ⬝ (μ₁(w) ⊕ μ₂(w)) (g₁, g₂)` equals
`l₁μ₁(w)g₁ + l₂μ₂(w)g₂`. -/
theorem append_dotProduct_blockDiagHom_mulVec {n₁ n₂ : ℕ}
    (μ₁ : FreeMonoid X →* Matrix (Fin n₁) (Fin n₁) K)
    (μ₂ : FreeMonoid X →* Matrix (Fin n₂) (Fin n₂) K) (l₁ g₁ : Fin n₁ → K) (l₂ g₂ : Fin n₂ → K)
    (w : FreeMonoid X) :
    Fin.append l₁ l₂ ⬝ᵥ (blockDiagHom μ₁ μ₂ w *ᵥ Fin.append g₁ g₂) =
      l₁ ⬝ᵥ (μ₁ w *ᵥ g₁) + l₂ ⬝ᵥ (μ₂ w *ᵥ g₂) := by
  have happ : ∀ (a : Fin n₁ → K) (b : Fin n₂ → K),
      Fin.append a b = Sum.elim a b ∘ finSumFinEquiv.symm := by
    intro a b
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [happ, happ]
  simp only [blockDiagHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [submatrix_mulVec_equiv, Equiv.symm_symm, comp_equiv_symm_dotProduct, fromBlocks_mulVec]
  simp [Function.comp_assoc, sumElim_dotProduct_sumElim]

/-- The direct sum of two representations: from representations `(n₁, μ₁, l₁, g₁)` and
`(n₂, μ₂, l₂, g₂)` there is one of size `n₁ + n₂` computing `l₁μ₁(w)g₁ + l₂μ₂(w)g₂`. -/
theorem exists_rep_add {n₁ n₂ : ℕ} (μ₁ : FreeMonoid X →* Matrix (Fin n₁) (Fin n₁) K)
    (μ₂ : FreeMonoid X →* Matrix (Fin n₂) (Fin n₂) K) (l₁ g₁ : Fin n₁ → K) (l₂ g₂ : Fin n₂ → K) :
    ∃ (μ : FreeMonoid X →* Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K) (l g : Fin (n₁ + n₂) → K),
      ∀ w, l ⬝ᵥ (μ w *ᵥ g) = l₁ ⬝ᵥ (μ₁ w *ᵥ g₁) + l₂ ⬝ᵥ (μ₂ w *ᵥ g₂) :=
  ⟨blockDiagHom μ₁ μ₂, Fin.append l₁ l₂, Fin.append g₁ g₂,
    append_dotProduct_blockDiagHom_mulVec μ₁ μ₂ l₁ g₁ l₂ g₂⟩

/-- The zero series is recognizable. -/
theorem isRecognizable_zero : IsRecognizable (0 : NCPowerSeries X K) :=
  ⟨1, one_pos, 1, 0, 0, fun w _ => by simp [coeff_zero]⟩

end NCPowerSeries

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Matrix

variable {X : Type*} {K : Type*} [CommRing K]

open Classical in
/-- The factorizations of `x w`: the trivial one `(1, x w)` and `(x u, v)` for `w = u v`. -/
theorem splits_of_mul (x : X) (w : FreeMonoid X) :
    splits (FreeMonoid.of x * w) = insert ((1 : FreeMonoid X), FreeMonoid.of x * w)
      ((splits w).map ⟨fun p => (FreeMonoid.of x * p.1, p.2), fun p q h => by
        simp only [Prod.mk.injEq, mul_right_inj] at h
        exact Prod.ext h.1 h.2⟩) := by
  ext ⟨a, b⟩
  simp only [mem_splits, Finset.mem_insert, Finset.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · intro h
    induction a using FreeMonoid.casesOn with
    | one => left; simpa using h
    | of_mul y a =>
      right
      rw [mul_assoc] at h
      have h' := congrArg FreeMonoid.toList h
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq] at h'
      obtain ⟨rfl, h'⟩ := h'
      exact ⟨a, b, mul_left_cancel h, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨u, v, rfl, rfl, rfl⟩)
    · exact one_mul _
    · exact mul_assoc _ _ _

/-- A sum over the factorizations of `x w` is the term for `(1, x w)` plus the sum over the
factorizations `(u, v)` of `w` of the term for `(x u, v)`. -/
theorem sum_splits_of_mul {M : Type*} [AddCommMonoid M] (f : FreeMonoid X × FreeMonoid X → M)
    (x : X) (w : FreeMonoid X) :
    ∑ p ∈ splits (FreeMonoid.of x * w), f p =
      f (1, FreeMonoid.of x * w) + ∑ p ∈ splits w, f (FreeMonoid.of x * p.1, p.2) := by
  classical
  rw [splits_of_mul, Finset.sum_insert, Finset.sum_map]
  · rfl
  · simp only [Finset.mem_map, not_exists, not_and]
    intro p _ h
    change (FreeMonoid.of x * p.1, p.2) = _ at h
    simpa using congrArg (fun q => FreeMonoid.length q.1) h

/-- A series with a representation indexed by any nonempty finite type is recognizable. -/
theorem isRecognizable_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : NCPowerSeries X K} (μ : FreeMonoid X →* Matrix ι ι K) (l g : ι → K)
    (h : ∀ w, w ≠ 1 → coeff w S = l ⬝ᵥ (μ w *ᵥ g)) : IsRecognizable S := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, Fintype.card_pos,
    (Matrix.reindexAlgEquiv K K e).toAlgHom.toRingHom.toMonoidHom.comp μ, l ∘ e.symm,
    g ∘ e.symm, fun w hw => ?_⟩
  rw [h w hw]
  change _ = (l ∘ e.symm : Fin (Fintype.card ι) → K) ⬝ᵥ (reindex e e (μ w) *ᵥ (g ∘ e.symm))
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self, Function.comp_id,
    dotProduct, Function.comp_apply]
  exact (Equiv.sum_comp e.symm (fun i => l i * (μ w *ᵥ g) i)).symm

/-- `l ⬝ᵥ ((A * vecMulVec g l' * D) *ᵥ g')` is the product of `l ⬝ᵥ (A *ᵥ g)` and
`l' ⬝ᵥ (D *ᵥ g')`. -/
theorem dotProduct_mul_vecMulVec_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m K) (D : Matrix n n K) (l g : m → K) (l' g' : n → K) :
    l ⬝ᵥ ((A * vecMulVec g l' * D) *ᵥ g') = (l ⬝ᵥ (A *ᵥ g)) * (l' ⬝ᵥ (D *ᵥ g')) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, mulVec_smul, dotProduct_smul]
  simp

/-- `l ⬝ᵥ ((vecMulVec g l' * D) *ᵥ g')` is the product of `l ⬝ᵥ g` and `l' ⬝ᵥ (D *ᵥ g')`. -/
theorem dotProduct_vecMulVec_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix n n K) (l g : m → K) (l' g' : n → K) :
    l ⬝ᵥ ((vecMulVec g l' * D) *ᵥ g') = (l ⬝ᵥ g) * (l' ⬝ᵥ (D *ᵥ g')) := by
  rw [← mulVec_mulVec, vecMulVec_mulVec, dotProduct_smul]
  simp

open Classical in
/-- The block upper-triangular representation built from `μ₁`, `μ₂` and `vecMulVec g l`: its
top-right block at `w` is a sum over the factorizations of `w`. -/
theorem lift_fromBlocks_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (μ₁ : FreeMonoid X →* Matrix m m K) (μ₂ : FreeMonoid X →* Matrix n n K) (g : m → K)
    (l : n → K) (w : FreeMonoid X) :
    FreeMonoid.lift (fun x => fromBlocks (μ₁ (.of x)) (μ₁ (.of x) * vecMulVec g l) 0
      (μ₂ (.of x))) w =
      fromBlocks (μ₁ w) (∑ p ∈ splits w, μ₁ p.1 * vecMulVec g l * μ₂ p.2 - vecMulVec g l * μ₂ w)
        0 (μ₂ w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [splits_one, fromBlocks_one]
  | of_mul x w ih =>
    rw [map_mul, ih, FreeMonoid.lift_eval_of, fromBlocks_multiply]
    simp only [map_mul, sum_splits_of_mul, Matrix.mul_sub, Matrix.mul_sum, map_one,
      Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc,
      sub_self, Finset.sum_const_zero]
    congr 1
    abel

end NCPowerSeries

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Matrix

section Field

variable {K : Type*} [Field K]

/-- The matrix `[I; c λ]`, with rows indexed by `ι ⊕ Unit`. -/
def inverseRow {ι : Type*} [DecidableEq ι] (c : K) (l : ι → K) : Matrix (ι ⊕ Unit) ι K :=
  Matrix.of fun i j => Sum.elim (fun i' => (1 : Matrix ι ι K) i' j) (fun _ => c * l j) i

/-- The matrix `[I, γ]`, with columns indexed by `ι ⊕ Unit`. -/
def inverseCol {ι : Type*} [DecidableEq ι] (g : ι → K) : Matrix ι (ι ⊕ Unit) K :=
  Matrix.of fun i j => Sum.elim (fun j' => (1 : Matrix ι ι K) i j') (fun _ => g i) j

/-- Multiplying `[I; c λ]` by a vector `u` gives `u` stacked on the scalar `c (λ ⬝ u)`. -/
theorem inverseRow_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (c : K) (l u : ι → K) :
    inverseRow c l *ᵥ u = Sum.elim u (fun _ => c * (l ⬝ᵥ u)) := by
  funext i
  rcases i with i | i
  · simp [inverseRow, Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp [inverseRow, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Multiplying `[I, γ]` by a vector `v` gives the top block of `v` plus `v(∗) γ`, where `∗` is
the extra index. -/
theorem inverseCol_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → K)
    (v : ι ⊕ Unit → K) :
    inverseCol g *ᵥ v = (fun i => v (Sum.inl i)) + v (Sum.inr ()) • g := by
  funext i
  simp [inverseCol, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
    mul_comm]

end Field

end NCPowerSeries

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Matrix

variable {X : Type*}

section RowSeries

variable {K : Type*} [CommRing K]

/-- The coefficient of `w` in `S - T` is the difference of the coefficients of `w`. -/
theorem coeff_sub (S T : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (S - T) = coeff w S - coeff w T := rfl

/-- The empty word has coefficient zero in `S * ofLetter x`. -/
theorem coeff_one_mul_ofLetter (S : NCPowerSeries X K) (x : X) :
    coeff 1 (S * ofLetter x) = 0 := by
  classical
  rw [coeff_mul, splits_one, Finset.sum_singleton]
  simp [coeff, ofLetter, ofWord]

open Classical in
/-- The coefficient of `w y` in `S * ofLetter x` is the coefficient of `w` in `S` if `y = x`,
and zero otherwise. -/
theorem coeff_mul_of_mul_ofLetter (S : NCPowerSeries X K) (w : FreeMonoid X) (x y : X) :
    coeff (w * FreeMonoid.of y) (S * ofLetter x) = if y = x then coeff w S else 0 := by
  rw [coeff_mul, Finset.sum_eq_single (w, FreeMonoid.of y)]
  · by_cases h : y = x
    · subst h; simp [coeff, ofLetter, ofWord]
    · simp [coeff, ofLetter, ofWord, h, FreeMonoid.of_injective.eq_iff]
  · rintro ⟨u, v⟩ hp hne
    rw [mem_splits] at hp
    simp only [coeff, ofLetter, ofWord]
    rw [if_neg, mul_zero]
    rintro rfl
    have h := congrArg (fun m => (FreeMonoid.toList m).reverse) hp
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.cons.injEq, List.reverse_inj] at h
    obtain ⟨rfl, h⟩ := h
    exact hne (by rw [FreeMonoid.toList.injective h])
  · intro h
    exact absurd (mem_splits (p := (w, FreeMonoid.of y)) (w := w * FreeMonoid.of y) |>.mpr rfl) h

/-- Every word is either empty or of the form `w' y` for a word `w'` and a letter `y`. -/
theorem eq_one_or_exists_eq_mul_of (w : FreeMonoid X) :
    w = 1 ∨ ∃ w' y, w = w' * FreeMonoid.of y := by
  rcases List.eq_nil_or_concat w.toList with h | ⟨L, b, h⟩
  · left
    exact FreeMonoid.toList.injective (by simpa using h)
  · right
    refine ⟨FreeMonoid.ofList L, b, FreeMonoid.toList.injective ?_⟩
    simpa using h

end RowSeries

end NCPowerSeries

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

namespace NCPowerSeries

open Matrix

variable {X : Type*}

section CommRing

variable {K : Type*} [CommRing K]

/-- Recognizability does not depend on the constant term: `S + α` is recognizable if and only if
`S` is (the first NOTE after Definition 6.5.3). -/
@[enumerative_combinatorics "lem_6_5_p197_recognizable_const"]
theorem isRecognizable_add_algebraMap_iff (S : NCPowerSeries X K) (c : K) :
    IsRecognizable (S + algebraMap K (NCPowerSeries X K) c) ↔ IsRecognizable S := by
  simp +contextual [IsRecognizable, coeff_add_algebraMap_of_ne_one]

/-- A series `S` is recognizable if and only if for some `m` there is a monoid homomorphism
`μ' : X* → K^{(m+1) × (m+1)}` with `⟨S, w⟩ = μ'(w)_{1, m+1}` for all `w ∈ X⁺` ((6.42), corrected:
the book conjugates `μ` by an invertible matrix of the same size `n`, which is impossible when
`n ≥ 2` and `λγ ≠ 0`; the size has to grow). -/
@[enumerative_combinatorics "lem_6_5_p198_recognizable_corner"]
theorem isRecognizable_iff_exists_corner (S : NCPowerSeries X K) :
    IsRecognizable S ↔
      ∃ (m : ℕ) (μ : FreeMonoid X →* Matrix (Fin (m + 1)) (Fin (m + 1)) K),
        ∀ w, w ≠ 1 → coeff w S = μ w 0 (Fin.last m) := by
  refine ⟨fun hS => ?_, fun ⟨m, μ, h⟩ =>
    ⟨m + 1, by omega, μ, Pi.single 0 1, Pi.single (Fin.last m) 1, fun w hw => by simp [h w hw]⟩⟩
  obtain ⟨m, -, μ, h⟩ := exists_corner_of_isRecognizable hS
  exact ⟨m, μ, h⟩

/-- Fact (i) of the proof of Theorem 6.5.7: every letter `x ∈ X` is a recognizable series. -/
@[enumerative_combinatorics "lem_6_5_p202_recognizable_letter"]
theorem isRecognizable_ofLetter (x : X) : IsRecognizable (ofLetter x : NCPowerSeries X K) := by
  classical
  let E : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]
  have hE : E * E = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  have hlen : ∀ {u v : FreeMonoid X}, u ≠ 1 → v ≠ 1 → u * v ≠ FreeMonoid.of x := by
    intro u v hu hv h
    have := congrArg FreeMonoid.length h
    rw [FreeMonoid.length_mul, FreeMonoid.length_of] at this
    rw [ne_eq, ← FreeMonoid.length_eq_zero] at hu hv
    omega
  let μ : FreeMonoid X →* Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun w => if w = 1 then 1 else if w = FreeMonoid.of x then E else 0
      map_one' := if_pos rfl
      map_mul' := fun u v => by
        by_cases hu : u = 1
        · simp [hu]
        by_cases hv : v = 1
        · simp [hv]
        rw [if_neg (fun h => hu (mul_eq_one'.mp h).1), if_neg (hlen hu hv), if_neg hu,
          if_neg hv]
        split_ifs <;> simp [hE] }
  rw [isRecognizable_iff_exists_corner]
  refine ⟨1, μ, fun w hw => ?_⟩
  change _ = (if w = 1 then 1 else if w = FreeMonoid.of x then E else 0) 0 (Fin.last 1)
  rw [if_neg hw]
  simp only [ofLetter, ofWord, coeff]
  split_ifs <;> simp [E]

/-- Fact (ii) of the proof of Theorem 6.5.7: if `S` and `T` are recognizable and `α, β ∈ K`, then
`αS + βT` is recognizable. -/
@[enumerative_combinatorics "lem_6_5_p202_recognizable_linear"]
theorem IsRecognizable.smul_add_smul {S T : NCPowerSeries X K} (hS : IsRecognizable S)
    (hT : IsRecognizable T) (α β : K) : IsRecognizable (α • S + β • T) := by
  obtain ⟨n₁, hn₁, μ₁, l₁, g₁, h₁⟩ := hS
  obtain ⟨n₂, -, μ₂, l₂, g₂, h₂⟩ := hT
  obtain ⟨μ, l, g, h⟩ := exists_rep_add μ₁ μ₂ (α • l₁) g₁ (β • l₂) g₂
  refine ⟨n₁ + n₂, by omega, μ, l, g, fun w hw => ?_⟩
  rw [h, coeff_add, coeff_smul, coeff_smul, h₁ w hw, h₂ w hw, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]

/-- Fact (iii) of the proof of Theorem 6.5.7: if `S` and `T` are recognizable, then `ST` is
recognizable. -/
@[enumerative_combinatorics "lem_6_5_p202_recognizable_mul"]
theorem IsRecognizable.mul {S T : NCPowerSeries X K} (hS : IsRecognizable S)
    (hT : IsRecognizable T) : IsRecognizable (S * T) := by
  obtain ⟨n₁, hn₁, μ₁, l₁, g₁, h₁⟩ := hS
  obtain ⟨n₂, -, μ₂, l₂, g₂, h₂⟩ := hT
  classical
  have hn : Nonempty (Fin n₁ ⊕ Fin n₂) := ⟨Sum.inl ⟨0, hn₁⟩⟩
  refine isRecognizable_of_fintype (FreeMonoid.lift fun x =>
      fromBlocks (μ₁ (.of x)) (μ₁ (.of x) * vecMulVec g₁ l₂) 0 (μ₂ (.of x)))
    (Sum.elim l₁ (constantCoeff S • l₂)) (Sum.elim ((constantCoeff T - l₂ ⬝ᵥ g₂) • g₁) g₂)
    fun w hw => ?_
  let a : FreeMonoid X → K := fun u => l₁ ⬝ᵥ (μ₁ u *ᵥ g₁)
  let b : FreeMonoid X → K := fun v => l₂ ⬝ᵥ (μ₂ v *ᵥ g₂)
  have key : ∀ p ∈ splits w, coeff p.1 S * coeff p.2 T = a p.1 * b p.2 +
      (if p = (1, w) then (constantCoeff S - a 1) * b w else 0) +
      (if p = (w, 1) then a w * (constantCoeff T - b 1) else 0) := by
    rintro ⟨u, v⟩ hp
    rw [mem_splits] at hp
    simp only at hp
    rcases eq_or_ne u 1 with rfl | hu
    · rw [one_mul] at hp
      subst hp
      rw [if_pos rfl, if_neg (by simp [hw]), h₂ v hw]
      change constantCoeff S * _ = _
      ring
    rcases eq_or_ne v 1 with rfl | hv
    · rw [mul_one] at hp
      subst hp
      rw [if_neg (by simp [hu]), if_pos rfl, h₁ u hu]
      change _ * constantCoeff T = _
      ring
    rw [if_neg (by simp [hu]), if_neg (by simp [hv]), h₁ u hu, h₂ v hv]
    ring
  rw [coeff_mul, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (mem_splits.mpr (one_mul w)),
    if_pos (mem_splits.mpr (mul_one w)), lift_fromBlocks_eq, fromBlocks_mulVec,
    sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, sub_mulVec,
    sum_mulVec, dotProduct_add, dotProduct_sub, dotProduct_sum,
    dotProduct_mul_vecMulVec_mul_mulVec, dotProduct_vecMulVec_mul_mulVec, mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, a, b, map_one, one_mulVec, smul_zero]
  ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Fact (iv) of the proof of Theorem 6.5.7: if `S` is recognizable and `⟨S, 1⟩ ≠ 0`, then
`S⁻¹` is recognizable. -/
@[enumerative_combinatorics "lem_6_5_p202_recognizable_inverse"]
theorem IsRecognizable.inverse {S : NCPowerSeries X K} (hS : IsRecognizable S)
    (h1 : constantCoeff S ≠ 0) : IsRecognizable (Ring.inverse S) := by
  obtain ⟨n, -, μ, l, g, hμ⟩ := hS
  set s₀ := constantCoeff S
  let N : FreeMonoid X →* Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K :=
    FreeMonoid.lift fun x => inverseRow (-s₀⁻¹) l * μ (FreeMonoid.of x) * inverseCol g
  let b₀ : Fin n ⊕ Unit → K := Sum.elim 0 fun _ => s₀⁻¹
  let t : NCPowerSeries X K := fun w => (N w *ᵥ b₀) (Sum.inr ())
  have hN : ∀ x w, N (FreeMonoid.of x * w) *ᵥ b₀ =
      Sum.elim (μ (FreeMonoid.of x) *ᵥ (inverseCol g *ᵥ (N w *ᵥ b₀)))
        (fun _ => -s₀⁻¹ * (l ⬝ᵥ (μ (FreeMonoid.of x) *ᵥ (inverseCol g *ᵥ (N w *ᵥ b₀))))) := by
    intro x w
    rw [map_mul, ← mulVec_mulVec, FreeMonoid.lift_eval_of, ← mulVec_mulVec, ← mulVec_mulVec,
      inverseRow_mulVec]
  -- `A w = ∑_{uv = w} ⟨t, v⟩ μ(u) γ` is the top block of `N(w) b₀`, corrected by `⟨t, w⟩ γ`.
  let A : FreeMonoid X → Fin n → K := fun w =>
    ∑ q ∈ splits w, coeff q.2 t • (μ q.1 *ᵥ g)
  have hA : ∀ w, inverseCol g *ᵥ (N w *ᵥ b₀) = A w := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one =>
      simp only [A, splits_one, Finset.sum_singleton, map_one, one_mulVec, inverseCol_mulVec]
      funext i
      simp [b₀, t, coeff]
    | of_mul x w ih =>
      calc inverseCol g *ᵥ (N (FreeMonoid.of x * w) *ᵥ b₀)
          = μ (FreeMonoid.of x) *ᵥ A w + coeff (FreeMonoid.of x * w) t • g := by
            rw [inverseCol_mulVec]
            refine congrArg₂ (· + ·) ?_ rfl
            rw [hN, ih]
            rfl
        _ = A (FreeMonoid.of x * w) := by
            change _ = ∑ q ∈ splits _, _
            rw [sum_splits_of_mul, add_comm, map_one, one_mulVec]
            refine congrArg₂ (· + ·) rfl ?_
            simp only [A, Matrix.mulVec_sum, map_mul, ← mulVec_mulVec, mulVec_smul]
  have ht : ∀ x w, coeff (FreeMonoid.of x * w) t =
      -s₀⁻¹ * (l ⬝ᵥ (μ (FreeMonoid.of x) *ᵥ A w)) := by
    intro x w
    change (N (FreeMonoid.of x * w) *ᵥ b₀) (Sum.inr ()) = _
    rw [hN, ← hA]
    rfl
  have hSt : S * t = 1 := by
    ext w
    induction w using FreeMonoid.inductionOn' with
    | one =>
      rw [coeff_mul, splits_one, Finset.sum_singleton, coeff_one, if_pos rfl]
      change s₀ * (N 1 *ᵥ b₀) (Sum.inr ()) = 1
      simp [b₀, h1]
    | of_mul x w _ =>
      rw [coeff_mul, sum_splits_of_mul, coeff_one, if_neg (by simp)]
      have hsum : ∑ q ∈ splits w, coeff (FreeMonoid.of x * q.1) S * coeff q.2 t =
          l ⬝ᵥ (μ (FreeMonoid.of x) *ᵥ A w) := by
        change _ = l ⬝ᵥ (μ (FreeMonoid.of x) *ᵥ ∑ q ∈ splits w, _)
        simp only [Matrix.mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hμ _ (by simp), map_mul, ← mulVec_mulVec, mul_comm]
      change s₀ * _ + _ = 0
      rw [hsum, ht]
      field_simp
      ring
  have hu : IsUnit S := (isUnit_iff_constantCoeff_ne_zero S).mpr h1
  have hinv : Ring.inverse S = t := by
    rw [← mul_one (Ring.inverse S), ← hSt, ← mul_assoc, Ring.inverse_mul_cancel S hu, one_mul]
  rw [hinv]
  refine isRecognizable_of_fintype N (Pi.single (Sum.inr ()) 1) b₀ fun w _ => ?_
  rw [single_dotProduct, one_mul]
  rfl

/-- Every rational series is recognizable, over any alphabet `X` (the "converse" half of the
proof of Theorem 6.5.7, from facts (i)-(iv)). -/
@[enumerative_combinatorics "lem_6_5_p202_rational_recognizable"]
theorem IsRational.isRecognizable {S : NCPowerSeries X K} (hS : IsRational S) :
    IsRecognizable S := by
  let A : Subalgebra K (NCPowerSeries X K) :=
    { carrier := {S | IsRecognizable S}
      mul_mem' := fun hS hT => hS.mul hT
      add_mem' := fun {S T} hS hT => by simpa using hS.smul_add_smul hT 1 1
      algebraMap_mem' := fun c => by
        simpa using (isRecognizable_add_algebraMap_iff (0 : NCPowerSeries X K) c).mpr
          isRecognizable_zero }
  have hA : ratSubalgebra ≤ A := by
    rw [ratSubalgebra_eq_sInf_letters]
    refine sInf_le ⟨isRecognizable_ofLetter, fun T hT h => ?_⟩
    have := hT.inverse ((isUnit_iff_constantCoeff_ne_zero T).mp h)
    rwa [← h.unit_spec, Ring.inverse_unit] at this
  exact hA hS

end Field

end NCPowerSeries

end EnumerativeCombinatorics
