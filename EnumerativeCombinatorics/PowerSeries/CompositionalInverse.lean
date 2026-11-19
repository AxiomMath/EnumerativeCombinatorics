/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Compositional inverses of power series (Proposition 5.4.1)

## Proposition 5.4.1

Section 5.4 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), pp. 36-37: a power
series `f = a₁x + a₂x² + ⋯` has a compositional inverse if and only if `a₁ ≠ 0`; the inverse is
unique; and a one-sided inverse with zero constant term is two-sided. Mathlib's
`PowerSeries.substInvOfIsUnit` is a compositional inverse in the sense of
`EnumerativeCombinatorics.IsCompInverse`.

## The monoid `xK[[x]]` under composition

The objects of Chapter 5 of Stanley, *Enumerative Combinatorics* Vol. 2 (Cambridge, 1999), that
several sections state results about: the lattice `Π_n` of partitions of `[n]`, the series
`∑_{n ≥ 1} f(n) xⁿ / n` and compositional inverses of power series are in
`EnumerativeCombinatorics.Definitions`; this section adds the monoid `xK[[x]]` of power series
with zero constant term under composition.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open PowerSeries

/-! ### Composition of power series (Sections 5.1-5.4) -/

/-- `xK[[x]]`: the power series with zero constant term (EC2 p. 36; p. 8, Theorem 5.1.11). -/
@[enumerative_combinatorics "def_5_4_p36_comp_monoid"]
def CompSeries (K : Type*) [CommRing K] : Type _ := {f : PowerSeries K // constantCoeff f = 0}

namespace CompSeries

variable {K : Type*} [CommRing K]

/-- The composition `f(g(x))` of two series with zero constant term. -/
noncomputable def comp (f g : CompSeries K) : CompSeries K :=
  ⟨f.1.subst g.1, constantCoeff_subst_eq_zero g.2 f.1 f.2⟩

/-- The underlying series of `comp f g` is the substitution of `g` into `f`. -/
@[simp] theorem comp_val (f g : CompSeries K) : (comp f g).1 = f.1.subst g.1 := rfl

/-- `xK[[x]]` is a monoid under composition, `f * g = f(g(x))`, with identity `x`. -/
noncomputable instance : Monoid (CompSeries K) where
  mul := comp
  one := ⟨X, by simp⟩
  mul_assoc f g h := Subtype.ext <| by
    simp only [HMul.hMul, Mul.mul, comp_val]
    exact subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' g.2)
      (HasSubst.of_constantCoeff_zero' h.2) f.1
  one_mul f := Subtype.ext <| by
    simp only [HMul.hMul, Mul.mul, comp_val]
    exact subst_X (HasSubst.of_constantCoeff_zero' f.2)
  mul_one f := Subtype.ext <| by
    simp only [HMul.hMul, Mul.mul, comp_val]
    exact X_subst f.1

/-- The underlying series of the product `f * g` is the substitution of `g` into `f`. -/
@[simp] theorem mul_val (f g : CompSeries K) : (f * g).1 = f.1.subst g.1 := rfl

/-- The underlying series of the identity `1` is `X`. -/
@[simp] theorem one_val : (1 : CompSeries K).1 = X := rfl

end CompSeries

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open PowerSeries

variable {K : Type*} [Field K]

/-- The coefficient of `x` in `f(g(x))`, for `g(0) = 0`, is `([x¹]f) ([x¹]g)`. -/
@[enumerative_combinatorics "lem_5_4_p36_coeff_one_subst"]
theorem coeff_one_subst_of_constantCoeff_eq_zero (f : PowerSeries K) {g : PowerSeries K}
    (hg : constantCoeff g = 0) : coeff 1 (f.subst g) = coeff 1 f * coeff 1 g := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg), finsum_eq_single _ 1]
  · simp
  · intro d hd
    simp only [smul_eq_mul, coeff_one_pow]
    obtain _ | _ | d := d <;> simp_all

/-- If `f(g(x)) = x` with `g(0) = 0`, then `[x¹]f ≠ 0`. -/
theorem coeff_one_ne_zero_of_subst_eq_X {f g : PowerSeries K} (hg : constantCoeff g = 0)
    (h : f.subst g = X) : coeff 1 f ≠ 0 := fun hzero => by
  simpa [coeff_one_subst_of_constantCoeff_eq_zero f hg, hzero] using congrArg (coeff 1) h

/-- Mathlib's inverse `f.substInvOfIsUnit h` of a series `f` with `f(0) = 0` and `[x¹]f` a unit
is a compositional inverse of `f`. -/
@[enumerative_combinatorics "lem_5_4_p36_substInv_isCompInverse"]
theorem isCompInverse_substInvOfIsUnit {f : PowerSeries K} (hf : constantCoeff f = 0)
    (h : IsUnit (coeff 1 f)) : IsCompInverse f (f.substInvOfIsUnit h) :=
  ⟨hf, f.constantCoeff_substInvOfIsUnit h, f.subst_substInvOfIsUnit_right hf h,
    f.subst_substInvOfIsUnit_left hf h⟩

/-- **Proposition 5.4.1(a).** A power series `f = a₁x + a₂x² + ⋯` has a compositional inverse if
and only if `a₁ ≠ 0`. -/
@[enumerative_combinatorics "prop_5_4_1a"]
theorem exists_isCompInverse_iff {f : PowerSeries K} (hf : constantCoeff f = 0) :
    (∃ g, IsCompInverse f g) ↔ coeff 1 f ≠ 0 :=
  ⟨fun ⟨_, _, hg, hfg, _⟩ => coeff_one_ne_zero_of_subst_eq_X hg hfg,
    fun h => ⟨_, isCompInverse_substInvOfIsUnit hf (isUnit_iff_ne_zero.mpr h)⟩⟩

/-- **Proposition 5.4.1(b).** A compositional inverse is unique. -/
@[enumerative_combinatorics "prop_5_4_1b"]
theorem IsCompInverse.eq {f g g' : PowerSeries K} (hg : IsCompInverse f g)
    (hg' : IsCompInverse f g') : g = g' := by
  obtain ⟨hf, hg, -, hgf⟩ := hg
  obtain ⟨-, hg', hfg', -⟩ := hg'
  exact congrArg Subtype.val (left_inv_eq_right_inv (M := CompSeries K) (a := ⟨f, hf⟩)
    (b := ⟨g, hg⟩) (c := ⟨g', hg'⟩) (Subtype.ext hgf) (Subtype.ext hfg'))

/-- If `f(0) = g(0) = 0` and `f(g(x)) = x`, then also `g(f(x)) = x`. -/
theorem subst_eq_X_of_subst_eq_X {f g : PowerSeries K} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (hfg : f.subst g = X) : g.subst f = X := by
  have hu := isUnit_iff_ne_zero.mpr (coeff_one_ne_zero_of_subst_eq_X hg hfg)
  have hIG := left_inv_eq_right_inv (M := CompSeries K) (a := ⟨f, hf⟩)
    (b := ⟨_, constantCoeff_substInvOfIsUnit f hu⟩) (c := ⟨g, hg⟩)
    (Subtype.ext (f.subst_substInvOfIsUnit_left hf hu)) (Subtype.ext hfg)
  rw [← show f.substInvOfIsUnit hu = g from congrArg Subtype.val hIG]
  exact f.subst_substInvOfIsUnit_left hf hu

/-- **Proposition 5.4.1(c).** If `f(0) = g(0) = 0` and `f(g(x)) = x` or `g(f(x)) = x`, then `g`
is the compositional inverse of `f`. -/
@[enumerative_combinatorics "prop_5_4_1c"]
theorem isCompInverse_of_subst_eq_X {f g : PowerSeries K} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (h : f.subst g = X ∨ g.subst f = X) : IsCompInverse f g := by
  rcases h with hfg | hgf
  · exact ⟨hf, hg, hfg, subst_eq_X_of_subst_eq_X hf hg hfg⟩
  · exact ⟨hf, hg, subst_eq_X_of_subst_eq_X hg hf hgf, hgf⟩

end EnumerativeCombinatorics
