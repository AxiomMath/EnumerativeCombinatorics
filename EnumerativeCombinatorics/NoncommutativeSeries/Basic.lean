/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Formal series in noncommuting variables: basic facts

The ring `K⟨⟨X⟩⟩` of formal series in noncommuting variables (Definition 6.5.1 of Stanley,
*Enumerative Combinatorics* Vol. 2 (Cambridge, 1999)) with its polynomials, rational and
recognizable series (Definitions 6.5.2, 6.5.3) and the abelianization `φ : K⟨⟨X⟩⟩ → K[[X]]` are in
`EnumerativeCombinatorics.Definitions`. This file adds their basic lemmas, the monomials as a
monoid homomorphism, convergence of series (p. 196), noncommutative polynomials as series, and `φ`
as a `K`-algebra homomorphism (p. 197).
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries Polynomial

namespace NCPowerSeries

open Finset Matrix

variable {X K : Type*}

/-- The free monoid `X*` has a finite multiplicative antidiagonal: the factorizations of a
word. -/
instance instHasMulAntidiagonalFreeMonoid : Finset.HasMulAntidiagonal (FreeMonoid X) where
  mulAntidiagonal := splits
  mem_mulAntidiagonal := mem_splits

noncomputable section

section Semiring

variable [Semiring K]

/-- The empty word is the monomial `1`. -/
theorem ofWord_one : (ofWord 1 : NCPowerSeries X K) = 1 := rfl

/-- Words multiply as monomials: `(uv) = u · v` in `K⟨⟨X⟩⟩`. -/
theorem ofWord_mul (u v : FreeMonoid X) :
    (ofWord (u * v) : NCPowerSeries X K) = ofWord u * ofWord v := by
  classical
  ext w
  rw [coeff_mul]
  have : ∀ p ∈ splits w, coeff p.1 (ofWord u : NCPowerSeries X K) * coeff p.2 (ofWord v) =
      if p = (u, v) then 1 else 0 := by
    rintro ⟨a, b⟩ -
    simp only [coeff, ofWord, Prod.mk.injEq]
    by_cases ha : a = u <;> by_cases hb : b = v <;> simp [ha, hb]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  simp only [coeff, ofWord, mem_splits]
  by_cases h : w = u * v
  · simp [h]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- The monomials as a monoid homomorphism `X* → K⟨⟨X⟩⟩`. -/
def ofWordHom : FreeMonoid X →* NCPowerSeries X K where
  toFun := ofWord
  map_one' := ofWord_one
  map_mul' := ofWord_mul

/-- A sequence `S₁, S₂, …` converges to `S` if for every word `w` only finitely many of the
`⟨Sₙ, w⟩` differ from `⟨S, w⟩` (p. 196). -/
@[enumerative_combinatorics "def_6_5_p196_convergence"]
def Converges (s : ℕ → NCPowerSeries X K) (S : NCPowerSeries X K) : Prop :=
  ∀ w, {n | coeff w (s n) ≠ coeff w S}.Finite

end Semiring

section CommRing

variable [CommRing K]

/-- A noncommutative polynomial, written in Mathlib's monoid algebra `K[X*]`, as a series: the
`K`-algebra homomorphism `K[X*] → K⟨⟨X⟩⟩` sending a word to its monomial. Substitution of series
for letters is `MonoidAlgebra.lift` on `K[X*]` (Definition 6.6.1). -/
def ofMonoidAlgebra : MonoidAlgebra K (FreeMonoid X) →ₐ[K] NCPowerSeries X K :=
  MonoidAlgebra.lift K (NCPowerSeries X K) (FreeMonoid X) ofWordHom

/-! #### The abelianization `φ : K⟨⟨X⟩⟩ → K[[X]]` (p. 197) -/

open Classical in
/-- The multiset of letters of a word, as a finitely supported function `X →₀ ℕ`. -/
def content (w : FreeMonoid X) : X →₀ ℕ := Multiset.toFinsupp (w.toList : Multiset X)

/-- A word lies in `wordsWithContent n` exactly when its content is `n`. -/
theorem mem_wordsWithContent {n : X →₀ ℕ} {w : FreeMonoid X} :
    w ∈ wordsWithContent n ↔ content w = n := by
  classical
  simp only [wordsWithContent, Finset.mem_map, Multiset.mem_toFinset, Multiset.mem_lists_iff,
    Function.Embedding.coeFn_mk, content, Multiset.toFinsupp_eq_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [FreeMonoid.toList_ofList, hl]
    rfl
  · intro h
    exact ⟨w.toList, by rw [← h]; rfl, FreeMonoid.ofList_toList w⟩

/-- The empty word has no letters. -/
theorem content_one : content (1 : FreeMonoid X) = 0 := by
  classical
  simp [content]

/-- The content of a concatenation is the sum of the contents. -/
theorem content_mul (u v : FreeMonoid X) : content (u * v) = content u + content v := by
  classical
  simp only [content, FreeMonoid.toList_mul, ← Multiset.coe_add, Multiset.toFinsupp_add]

/-- The one-letter word `x` contains `x` once and no other letter. -/
theorem content_of (x : X) : content (FreeMonoid.of x) = Finsupp.single x 1 := by
  classical
  simp [content]

/-- The abelianization sends `1` to `1`. -/
theorem abelianize_one : abelianize (1 : NCPowerSeries X K) = 1 := by
  classical
  ext n
  rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_apply]
  simp [abelianize, coeff_one, mem_wordsWithContent, content_one, eq_comm]

/-- The abelianization is multiplicative: `φ(ST) = φ(S) φ(T)`. -/
theorem abelianize_mul (S T : NCPowerSeries X K) :
    abelianize (S * T) = abelianize S * abelianize T := by
  classical
  ext n
  rw [MvPowerSeries.coeff_mul]
  simp only [MvPowerSeries.coeff_apply, abelianize, coeff_mul, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun p _ => (Finset.sum_product' _ _ _).symm, Finset.sum_sigma',
    Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨(content x.2.1, content x.2.2), x.2⟩)
    (fun x => ⟨x.2.1 * x.2.2, x.2⟩)
  · rintro ⟨w, ⟨u, v⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits, mem_wordsWithContent,
      Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by rw [← content_mul, h.2, h.1], trivial, trivial⟩
  · rintro ⟨⟨a, b⟩, ⟨u, v⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits, mem_wordsWithContent,
      Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by rw [content_mul, h.2.1, h.2.2, h.1], trivial⟩
  · rintro ⟨w, ⟨u, v⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits, mem_wordsWithContent] at h
    simp [h.2]
  · rintro ⟨⟨a, b⟩, ⟨u, v⟩⟩ h
    simp only [Finset.mem_sigma, mem_wordsWithContent,
      Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h
    simp [h.2.1, h.2.2]
  · intros
    rfl

/-- The abelianization sends the letter `x` to the variable `x`. -/
theorem abelianize_ofLetter (x : X) :
    abelianize (ofLetter x : NCPowerSeries X K) = MvPowerSeries.X x := by
  classical
  ext n
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_apply]
  simp [abelianize, ofLetter, ofWord, coeff, mem_wordsWithContent, content_of, eq_comm]

/-- The abelianization sends `0` to `0`. -/
theorem abelianize_zero : abelianize (0 : NCPowerSeries X K) = 0 := by
  ext n
  rw [map_zero, MvPowerSeries.coeff_apply]
  simp [abelianize, coeff_zero]

/-- The abelianization is additive: `φ(S + T) = φ(S) + φ(T)`. -/
theorem abelianize_add (S T : NCPowerSeries X K) :
    abelianize (S + T) = abelianize S + abelianize T := by
  ext n
  rw [map_add]
  simp only [MvPowerSeries.coeff_apply, abelianize, coeff_add, Finset.sum_add_distrib]

/-- The abelianization commutes with scalar multiplication: `φ(c S) = c φ(S)`. -/
theorem abelianize_smul (c : K) (S : NCPowerSeries X K) :
    abelianize (c • S) = c • abelianize S := by
  ext n
  rw [MvPowerSeries.coeff_smul]
  simp only [MvPowerSeries.coeff_apply, abelianize, coeff_smul, Finset.mul_sum]

/-- The abelianization `φ : K⟨⟨X⟩⟩ → K[[X]]` as a `K`-algebra homomorphism, `φ(x) = x`
(p. 197). -/
def abelianizeAlgHom : NCPowerSeries X K →ₐ[K] MvPowerSeries X K where
  toFun := abelianize
  map_one' := abelianize_one
  map_mul' := abelianize_mul
  map_zero' := abelianize_zero
  map_add' := abelianize_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, abelianize_smul,
      abelianize_one]

end CommRing

end

end NCPowerSeries

end EnumerativeCombinatorics
