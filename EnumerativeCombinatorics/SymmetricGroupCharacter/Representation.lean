/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.RepresentationTheory.FinGroupCharZero
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import EnumerativeCombinatorics.SymmetricFunction.Basic

/-!
# Two facts from the representation theory of finite groups

The two standard facts of representation theory that Section 7.18 of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999), cites on pp. 350 and 353-354:

* `exists_fdRep_character_eq_eta`: the induced class function `η^α = 1_{𝔖_α}^{𝔖ₙ}` is the
  character of a complex representation of `𝔖ₙ`, the permutation representation of `𝔖ₙ` on the
  left cosets of the Young subgroup `𝔖_α` (p. 350);
* `exists_simple_character_eq_or_eq_neg`: in any finite group
  `G`, a virtual character `χ_V - χ_W` of norm `1` is `±χ_U` for a simple representation `U`
  (pp. 353-354).

## Characters as sums of irreducible characters

For a finite group `G` and an algebraically closed field `k` of characteristic zero:

* an irreducible representation gives a simple object of `FDRep k G`
  (`EnumerativeCombinatorics.simple_of_isIrreducible`);
* the trace of a representation is the sum of the characters of two complementary
  subrepresentations (`EnumerativeCombinatorics.trace_eq_character_add_character`);
* by Maschke's theorem, the trace of every finite-dimensional representation is a finite sum of
  characters of simple objects of `FDRep k G`
  (`EnumerativeCombinatorics.exists_character_eq_sum_character_simple`);
* a difference of two sums of simple characters of norm one is `±` a simple character
  (`EnumerativeCombinatorics.exists_simple_of_sum_sub_sum`).

## Virtual characters of norm one

The standard fact of representation theory cited on pp. 353-354 of Stanley, *Enumerative
Combinatorics* Vol. 2 (Cambridge, 1999): in any finite group `G`, a virtual character
`χ_V - χ_W` of norm `1` is `±χ_U` for a simple representation `U`.

The scalar product of complex characters is Mathlib's, as in `FDRep.char_orthonormal`:
`⟨χ, ψ⟩ = (1/#G) ∑_{g ∈ G} χ(g) ψ(g⁻¹)`.

## The permutation character on the cosets of a subgroup

For a finite group `G` and a subgroup `H`, the character of the permutation representation of
`G` on the left cosets `G ⧸ H` is the induced class function `1_H^G`: its value at `g` is the
number of cosets fixed by `g`, which is `(#H)⁻¹ · #{x ∈ G : x⁻¹ g x ∈ H}`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open CategoryTheory

universe u

/-- An irreducible representation is a simple object of `FDRep k G`. -/
theorem simple_of_isIrreducible {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] (V : FDRep k G) (h : Representation.IsIrreducible V.ρ) :
    Simple V := by
  rw [FDRep.simple_iff_end_is_rank_one]
  have : ((forget₂ (FDRep k G) (Rep k G)).obj V).ρ.IsIrreducible := by
    rw [FDRep.forget₂_ρ]; exact h
  have : FiniteDimensional k ((forget₂ (FDRep k G) (Rep k G)).obj V) :=
    inferInstanceAs (FiniteDimensional k V)
  rw [((FDRep.forget₂HomLinearEquiv V V).symm.trans (Rep.homLinearEquiv _ _)).finrank_eq]
  exact Representation.IsIrreducible.finrank_intertwiningMap_self _

/-- Complementary subrepresentations have complementary underlying submodules. -/
theorem Subrepresentation.isCompl_toSubmodule {k G X : Type*} [Field k] [Monoid G]
    [AddCommGroup X] [Module k X] {ρ : Representation k G X} {σ τ : Subrepresentation ρ}
    (h : IsCompl σ τ) : IsCompl σ.toSubmodule τ.toSubmodule := by
  refine IsCompl.of_eq ?_ ?_
  · rw [← Subrepresentation.toSubmodule_inf, h.inf_eq_bot]; rfl
  · rw [← Subrepresentation.toSubmodule_sup, h.sup_eq_top]; rfl

/-- The trace of `ρ g` is the sum of the characters of two complementary subrepresentations. -/
theorem trace_eq_character_add_character {k G X : Type u} [Field k] [Monoid G] [AddCommGroup X]
    [Module k X] [FiniteDimensional k X] {ρ : Representation k G X} {σ τ : Subrepresentation ρ}
    (h : IsCompl σ τ) (g : G) :
    LinearMap.trace k X (ρ g) = (FDRep.of σ.toRepresentation).character g +
      (FDRep.of τ.toRepresentation).character g := by
  let N : Fin 2 → Submodule k X := ![σ.toSubmodule, τ.toSubmodule]
  have hN : DirectSum.IsInternal N :=
    (DirectSum.isInternal_submodule_iff_isCompl N (i := 0) (j := 1) (by decide)
      (by ext i; fin_cases i <;> simp)).2 (Subrepresentation.isCompl_toSubmodule h)
  have hf : ∀ i, Set.MapsTo (ρ g) (N i) (N i) := by
    intro i
    fin_cases i
    · exact fun v hv => σ.apply_mem_toSubmodule g hv
    · exact fun v hv => τ.apply_mem_toSubmodule g hv
  rw [LinearMap.trace_eq_sum_trace_restrict hN hf, Fin.sum_univ_two]
  rfl

/-- The trace of a finite-dimensional representation of dimension `n` is a finite sum of
characters of simple objects of `FDRep k G`. -/
theorem exists_trace_eq_sum_character_simple_aux {k G : Type u} [Field k] [IsAlgClosed k]
    [Group G] [Finite G] [NeZero (Nat.card G : k)] (n : ℕ) :
    ∀ {X : Type u} [AddCommGroup X] [Module k X] [FiniteDimensional k X]
      (ρ : Representation k G X), Module.finrank k X = n →
      ∃ (m : ℕ) (S : Fin m → FDRep k G), (∀ i, Simple (S i)) ∧
        ∀ g, LinearMap.trace k X (ρ g) = ∑ i, (S i).character g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X _ _ _ ρ hn
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨0, Fin.elim0, fun i => i.elim0, fun g => ?_⟩
    simp [Subsingleton.elim (ρ g) 0]
  by_cases hirr : ρ.IsIrreducible
  · have : Simple (FDRep.of ρ) := simple_of_isIrreducible _ (by rw [FDRep.of_ρ']; exact hirr)
    refine ⟨1, ![FDRep.of ρ], fun i => ?_, fun g => ?_⟩
    · fin_cases i
      exact this
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
        Finset.sum_singleton]
      rfl
  have hnt : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  obtain ⟨a, ha⟩ : ∃ a : Subrepresentation ρ, a ≠ ⊥ ∧ a ≠ ⊤ := by
    by_contra! hc
    exact hirr ((isSimpleOrder_iff _).2 ⟨hnt, fun a => (em (a = ⊥)).imp id (hc a)⟩)
  obtain ⟨b, hab⟩ := exists_isCompl a
  have hlt : ∀ c : Subrepresentation ρ, c ≠ ⊤ → Module.finrank k c.toSubmodule < n := by
    intro c hc
    rw [← hn]
    exact Submodule.finrank_lt fun h => hc (Subrepresentation.toSubmodule_injective h)
  have hb : b ≠ ⊤ := fun h => ha.1 (by simpa [h] using hab.inf_eq_bot)
  obtain ⟨m₁, S₁, hS₁, h₁⟩ := ih _ (hlt a ha.2) a.toRepresentation rfl
  obtain ⟨m₂, S₂, hS₂, h₂⟩ := ih _ (hlt b hb) b.toRepresentation rfl
  refine ⟨m₁ + m₂, Fin.append S₁ S₂, fun i => ?_, fun g => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hS₁ i
    · rw [Fin.append_right]; exact hS₂ i
  · rw [trace_eq_character_add_character hab, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact congrArg₂ (· + ·) (h₁ g) (h₂ g)

/-- The character of a finite-dimensional representation is a finite sum of characters of
simple objects of `FDRep k G`. -/
theorem exists_character_eq_sum_character_simple {k G : Type u} [Field k] [IsAlgClosed k]
    [Group G] [Finite G] [NeZero (Nat.card G : k)] (V : FDRep k G) :
    ∃ (m : ℕ) (S : Fin m → FDRep k G), (∀ i, Simple (S i)) ∧
      ∀ g, V.character g = ∑ i, (S i).character g :=
  exists_trace_eq_sum_character_simple_aux _ V.ρ rfl

/-- The normalized scalar product of two finite sums of functions is the double sum of the
scalar products. -/
theorem inner_sum_sum {k G : Type*} [Field k] [Group G] [Fintype G] {n m : ℕ}
    (φ : Fin n → G → k) (ψ : Fin m → G → k) :
    (Nat.card G : k)⁻¹ * ∑ g, (∑ i, φ i g) * (∑ j, ψ j g⁻¹) =
      ∑ i, ∑ j, (Nat.card G : k)⁻¹ * ∑ g, φ i g * ψ j g⁻¹ := by
  calc _ = ∑ g, ∑ j, ∑ i, (Nat.card G : k)⁻¹ * (φ i g * ψ j g⁻¹) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ g, ∑ i, ∑ j, (Nat.card G : k)⁻¹ * (φ i g * ψ j g⁻¹) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ g, ∑ j, (Nat.card G : k)⁻¹ * (φ i g * ψ j g⁻¹) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ g, (Nat.card G : k)⁻¹ * (φ i g * ψ j g⁻¹) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

/-- The normalized scalar product of a difference expands into four scalar products. -/
theorem inner_sub_sub {k G : Type*} [Field k] [Group G] [Fintype G] (a b c d : G → k) :
    (Nat.card G : k)⁻¹ * ∑ g, (a g - b g) * (c g - d g) =
      (Nat.card G : k)⁻¹ * ∑ g, a g * c g - (Nat.card G : k)⁻¹ * ∑ g, a g * d g -
        (Nat.card G : k)⁻¹ * ∑ g, b g * c g + (Nat.card G : k)⁻¹ * ∑ g, b g * d g := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

open Classical in
/-- The normalized scalar product of two sums of simple characters counts the isomorphic pairs
of summands. -/
theorem inner_sum_character_simple {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    [Fintype G] [Invertible (Nat.card G : k)] {n m : ℕ} (S : Fin n → FDRep k G)
    (T : Fin m → FDRep k G) (hS : ∀ i, Simple (S i)) (hT : ∀ j, Simple (T j)) :
    (Nat.card G : k)⁻¹ * ∑ g, (∑ i, (S i).character g) * (∑ j, (T j).character g⁻¹) =
      ∑ i, ∑ j, if Nonempty (S i ≅ T j) then 1 else 0 := by
  rw [inner_sum_sum (fun i => (S i).character) (fun j => (T j).character)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := hS i
  have := hT j
  exact FDRep.char_orthonormal _ _

open Classical in
/-- The number of isomorphic ordered pairs among `n` objects is at least `n`. -/
theorem le_sum_sum_ite_nonempty_iso {C : Type*} [Category C] {n : ℕ} (S : Fin n → C) :
    n ≤ ∑ i, ∑ j, if Nonempty (S i ≅ S j) then 1 else 0 := by
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
        refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
          if Nonempty (S i ≅ S j) then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        simp [show Nonempty (S i ≅ S i) from ⟨Iso.refl _⟩]

/-- If no summand of `∑ χ_{S_i}` is isomorphic to a summand of `∑ χ_{T_j}` and the difference
has norm one, then it is `±` a simple character. -/
theorem exists_simple_of_sum_sub_sum_of_isEmpty {k G : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Fintype G] {n m : ℕ} (S : Fin n → FDRep k G) (T : Fin m → FDRep k G)
    (hS : ∀ i, Simple (S i)) (hT : ∀ j, Simple (T j)) (hST : ∀ i j, IsEmpty (S i ≅ T j))
    (h : (Nat.card G : k)⁻¹ * ∑ g, (∑ i, (S i).character g - ∑ j, (T j).character g) *
      (∑ i, (S i).character g⁻¹ - ∑ j, (T j).character g⁻¹) = 1) :
    ∃ U : FDRep k G, Simple U ∧
      ((∀ g, ∑ i, (S i).character g - ∑ j, (T j).character g = U.character g) ∨
        ∀ g, ∑ i, (S i).character g - ∑ j, (T j).character g = -U.character g) := by
  classical
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  rw [inner_sub_sub (fun g => ∑ i, (S i).character g) (fun g => ∑ j, (T j).character g)
    (fun g => ∑ i, (S i).character g⁻¹) (fun g => ∑ j, (T j).character g⁻¹)] at h
  simp only [inner_sum_character_simple _ _ hS hT, inner_sum_character_simple _ _ hT hS,
    inner_sum_character_simple _ _ hS hS, inner_sum_character_simple _ _ hT hT] at h
  have hST' : ∀ i j, ¬Nonempty (S i ≅ T j) := fun i j => not_nonempty_iff.2 (hST i j)
  have hTS' : ∀ j i, ¬Nonempty (T j ≅ S i) := fun j i ⟨e⟩ => (hST i j).false e.symm
  simp only [hST', hTS', if_false, Finset.sum_const_zero, sub_zero] at h
  have hN : (∑ i, ∑ i', if Nonempty (S i ≅ S i') then 1 else 0) +
      (∑ j, ∑ j', if Nonempty (T j ≅ T j') then 1 else 0) = 1 := by
    exact_mod_cast h
  have hle := add_le_add (le_sum_sum_ite_nonempty_iso S) (le_sum_sum_ite_nonempty_iso T)
  rw [hN] at hle
  rcases n with _ | _ | n <;> rcases m with _ | _ | m <;> try omega
  · simp at hN
  · exact ⟨T 0, hT 0, Or.inr fun g => by simp⟩
  · exact ⟨S 0, hS 0, Or.inl fun g => by simp⟩

/-- A difference `∑ χ_{S_i} - ∑ χ_{T_j}` of sums of simple characters of norm one is `±` a
simple character. -/
theorem exists_simple_of_sum_sub_sum {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Fintype G] (n : ℕ) :
    ∀ {m : ℕ} (S : Fin n → FDRep k G) (T : Fin m → FDRep k G), (∀ i, Simple (S i)) →
      (∀ j, Simple (T j)) →
      (Nat.card G : k)⁻¹ * ∑ g, (∑ i, (S i).character g - ∑ j, (T j).character g) *
        (∑ i, (S i).character g⁻¹ - ∑ j, (T j).character g⁻¹) = 1 →
      ∃ U : FDRep k G, Simple U ∧
        ((∀ g, ∑ i, (S i).character g - ∑ j, (T j).character g = U.character g) ∨
          ∀ g, ∑ i, (S i).character g - ∑ j, (T j).character g = -U.character g) := by
  induction n with
  | zero =>
    intro m S T hS hT h
    exact exists_simple_of_sum_sub_sum_of_isEmpty S T hS hT (fun i => i.elim0) h
  | succ n ih =>
    intro m S T hS hT h
    by_cases hc : ∃ i j, Nonempty (S i ≅ T j)
    · obtain ⟨i, j, ⟨e⟩⟩ := hc
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos j).ne'
      have key : ∀ g, ∑ i, (S i).character g - ∑ j, (T j).character g =
          ∑ i', (S (i.succAbove i')).character g - ∑ j', (T (j.succAbove j')).character g := by
        intro g
        rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j, FDRep.char_iso e]
        ring
      simp only [key] at h ⊢
      exact ih _ _ (fun i' => hS _) (fun j' => hT _) h
    · push Not at hc
      exact exists_simple_of_sum_sub_sum_of_isEmpty S T hS hT hc h

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open CategoryTheory

/-- A virtual character of norm one is `±` an irreducible character (pp. 353-354): if `V`, `W`
are finite-dimensional complex representations of a finite group `G` and
`⟨χ_V - χ_W, χ_V - χ_W⟩ = 1`, then `χ_V - χ_W = χ_U` or `χ_V - χ_W = -χ_U` for a simple
representation `U` of `G`. -/
@[enumerative_combinatorics "lem_7_18_p354_orthonormal_virtual"]
theorem exists_simple_character_eq_or_eq_neg {G : Type} [Group G] [Fintype G] (V W : FDRep ℂ G)
    (h : (Nat.card G : ℂ)⁻¹ * ∑ g, (V.character g - W.character g) *
      (V.character g⁻¹ - W.character g⁻¹) = 1) :
    ∃ U : FDRep ℂ G, Simple U ∧
      ((∀ g, V.character g - W.character g = U.character g) ∨
        ∀ g, V.character g - W.character g = -U.character g) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨n, S, hS, hV⟩ := exists_character_eq_sum_character_simple V
  obtain ⟨m, T, hT, hW⟩ := exists_character_eq_sum_character_simple W
  simp only [hV, hW] at h ⊢
  exact exists_simple_of_sum_sub_sum n S T hS hT h

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open CategoryTheory

variable {G : Type} [Group G] [Fintype G] (H : Subgroup G)

omit [Fintype G] in
/-- The trace of `g` acting on `ℂ[G ⧸ H]` is the number of cosets fixed by `g`. -/
theorem trace_ofMulAction_quotient [DecidableEq (G ⧸ H)] [Fintype (G ⧸ H)] (g : G) :
    LinearMap.trace ℂ _ (Representation.ofMulAction ℂ G (G ⧸ H) g) =
      (Finset.univ.filter fun q : G ⧸ H => g • q = q).card := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis (G ⧸ H) ℂ), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    Representation.ofMulAction_single]
  simp [MonoidAlgebra.basis, Finsupp.single_apply, Finset.sum_boole]

/-- `#{x ∈ G : x⁻¹ g x ∈ H} = #H · #{xH : g • xH = xH}`. -/
theorem card_conj_mem_eq_card_mul_card_fixed [DecidableEq (G ⧸ H)] [Fintype (G ⧸ H)]
    [DecidablePred (· ∈ H)] [Fintype H] (g : G) :
    (Finset.univ.filter fun x : G => x⁻¹ * g * x ∈ H).card =
      Fintype.card H * (Finset.univ.filter fun q : G ⧸ H => g • q = q).card := by
  have key : ∀ x : G, g • (x : G ⧸ H) = x ↔ x⁻¹ * g * x ∈ H := by
    intro x
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, ← H.inv_mem_iff]
    simp [mul_assoc]
  simp_rw [← key]
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ← Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  exact QuotientGroup.card_preimage_mk H {q : G ⧸ H | g • q = q}

/-- The induced class function `1_H^G` at `g` is the number of cosets of `H` fixed by `g`. -/
theorem indClassFun_one_eq_card_fixed [DecidableEq G] [Fintype H] [DecidableEq (G ⧸ H)]
    [Fintype (G ⧸ H)] (g : G) :
    indClassFun H.subtype (fun _ => 1) g =
      (Finset.univ.filter fun q : G ⧸ H => g • q = q).card := by
  classical
  have hH : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∀ x : G, (∑ h : H, if H.subtype h = x⁻¹ * g * x then (1 : ℚ) else 0) =
      if x⁻¹ * g * x ∈ H then 1 else 0 := by
    intro x
    rw [Finset.sum_boole]
    split_ifs with hx
    · rw [Finset.card_eq_one.mpr ⟨⟨_, hx⟩, ?_⟩]
      · simp
      · ext h
        rw [Finset.mem_filter_univ, Finset.mem_singleton, Subtype.ext_iff]
        rfl
    · rw [Finset.filter_false_of_mem]
      · simp
      · rintro h - hh
        exact hx (hh ▸ h.2)
  simp only [indClassFun, hsum, Finset.sum_boole]
  rw [card_conj_mem_eq_card_mul_card_fixed H g, Nat.cast_mul, inv_mul_cancel_left₀ hH]

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open CategoryTheory

/-- `η^α` is a character (p. 350): for a composition `α` of `n` there is a finite-dimensional
complex representation `V` of `𝔖ₙ` (the permutation representation on `𝔖ₙ/𝔖_α`) whose character
is the induced class function `η^α = 1_{𝔖_α}^{𝔖ₙ}`. -/
@[enumerative_combinatorics "lem_7_18_p350_eta_isCharacter"]
theorem exists_fdRep_character_eq_eta {n : ℕ} (α : Composition n) :
    ∃ V : FDRep ℂ (Equiv.Perm (Fin n)), ∀ w, V.character w = (eta α w : ℂ) := by
  classical
  refine ⟨FDRep.of (Representation.ofMulAction ℂ _ (Equiv.Perm (Fin n) ⧸ youngSubgroup α)),
    fun g => ?_⟩
  rw [show eta α g = _ from indClassFun_one_eq_card_fixed (youngSubgroup α) g, Rat.cast_natCast]
  exact trace_ofMulAction_quotient (youngSubgroup α) g

end EnumerativeCombinatorics
