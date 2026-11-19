/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Counting.Multiset

/-!
# Lattice paths (Section 1.2)

Lattice paths in `ℤ ^ d` and Proposition 1.2.1 of Stanley, *Enumerative Combinatorics* Vol. 1:
the lattice paths from the origin to `(a₁, …, a_d)` with unit coordinate steps are counted by
the multinomial coefficient `(a₁ + ⋯ + a_d; a₁, …, a_d)`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The lattice path with unit coordinate steps whose `i`-th step is `e_{w i}`: its `j`-th vertex
is the sum of the first `j` steps. -/
def latticePathOfWord {d n : ℕ} (w : Fin n → Fin d) : Fin (n + 1) → Fin d → ℤ :=
  fun j => ∑ i with i.castSucc < j, Pi.single (w i) 1

/-- The path of a word starts at the origin. -/
@[simp]
theorem latticePathOfWord_zero {d n : ℕ} (w : Fin n → Fin d) : latticePathOfWord w 0 = 0 := by
  simp [latticePathOfWord]

/-- The `m`-th step of the path of `w` is the unit vector `e_{w m}`. -/
theorem latticePathOfWord_succ_sub_castSucc {d n : ℕ} (w : Fin n → Fin d) (m : Fin n) :
    latticePathOfWord w m.succ - latticePathOfWord w m.castSucc = Pi.single (w m) 1 := by
  have h : (univ.filter fun i : Fin n => i.castSucc < m.succ) =
      insert m (univ.filter fun i : Fin n => i.castSucc < m.castSucc) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.castSucc_lt_succ_iff,
      Fin.castSucc_lt_castSucc_iff]
    exact le_iff_eq_or_lt
  rw [latticePathOfWord, latticePathOfWord, h, sum_insert (by simp)]
  abel

/-- The `c`-th coordinate of the endpoint of the path of `w` is the number of letters of `w`
equal to `c`. -/
theorem latticePathOfWord_last_apply {d n : ℕ} (w : Fin n → Fin d) (c : Fin d) :
    latticePathOfWord w (Fin.last n) c = (#{i | w i = c} : ℤ) := by
  simp [latticePathOfWord, Fin.castSucc_lt_last, Finset.sum_apply, Pi.single_apply, eq_comm]

/-- The path of a word is a lattice path with unit coordinate steps. -/
theorem isLatticePath_latticePathOfWord {d n : ℕ} (w : Fin n → Fin d) :
    IsLatticePath (Set.range fun i => Pi.single i 1) (latticePathOfWord w) :=
  fun m => ⟨w m, (latticePathOfWord_succ_sub_castSucc w m).symm⟩

/-- Distinct words give distinct lattice paths. -/
theorem latticePathOfWord_injective {d n : ℕ} :
    Function.Injective (latticePathOfWord : (Fin n → Fin d) → _) := by
  intro w w' h
  funext m
  have := latticePathOfWord_succ_sub_castSucc w m
  rw [h, latticePathOfWord_succ_sub_castSucc] at this
  by_contra hne
  simpa [Ne.symm hne] using congrFun this (w m)

/-- Every lattice path with unit coordinate steps starting at the origin is the path of its
step word. -/
theorem exists_eq_latticePathOfWord {d k : ℕ} (v : Fin (k + 1) → Fin d → ℤ)
    (hv : IsLatticePath (Set.range fun i => Pi.single i 1) v) (h0 : v 0 = 0) :
    ∃ w : Fin k → Fin d, v = latticePathOfWord w := by
  choose w hw using hv
  beta_reduce at hw
  refine ⟨w, funext fun j => ?_⟩
  induction j using Fin.induction with
  | zero => simp [h0]
  | succ m ih =>
    rw [← sub_add_cancel (v m.succ) (v m.castSucc), ← hw m, ih,
      ← latticePathOfWord_succ_sub_castSucc w m, sub_add_cancel]

/-- The lattice paths (of any length) in `ℤ ^ d` from the origin to `(a₁, …, a_d)` with steps
the unit vectors `e₁, …, e_d` are counted by the multinomial coefficient
`(a₁ + ⋯ + a_d; a₁, …, a_d)`. -/
@[enumerative_combinatorics "prop_1_2_1"]
theorem ncard_latticePaths {d : ℕ} (a : Fin d → ℕ) :
    {p : Σ k : ℕ, Fin (k + 1) → Fin d → ℤ |
        IsLatticePath (Set.range fun i => Pi.single i 1) p.2 ∧ p.2 0 = 0 ∧
          p.2 (Fin.last p.1) = fun i => (a i : ℤ)}.ncard = Nat.multinomial univ a := by
  classical
  have hset : {p : Σ k : ℕ, Fin (k + 1) → Fin d → ℤ |
        IsLatticePath (Set.range fun i => Pi.single i 1) p.2 ∧ p.2 0 = 0 ∧
          p.2 (Fin.last p.1) = fun i => (a i : ℤ)} =
      (fun w => (⟨∑ c, a c, latticePathOfWord w⟩ : Σ k : ℕ, Fin (k + 1) → Fin d → ℤ)) ''
        (wordsOf a : Set (Fin (∑ c, a c) → Fin d)) := by
    ext ⟨k, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, wordsOf, mem_filter, mem_univ,
      true_and]
    constructor
    · rintro ⟨hv, h0, hlast⟩
      obtain ⟨w, rfl⟩ := exists_eq_latticePathOfWord v hv h0
      have hcount : ∀ c, #{i | w i = c} = a c := fun c => by
        exact_mod_cast (latticePathOfWord_last_apply w c).symm.trans (congrFun hlast c)
      obtain rfl : k = ∑ c, a c := by
        simp_rw [← hcount]
        rw [← card_eq_sum_card_fiberwise (fun i _ => mem_univ (w i)), card_univ, Fintype.card_fin]
      exact ⟨w, hcount, rfl⟩
    · rintro ⟨w, hw, ⟨⟩⟩
      exact ⟨isLatticePath_latticePathOfWord w, latticePathOfWord_zero w,
        funext fun c => by rw [latticePathOfWord_last_apply, hw]⟩
  have hinj : Function.Injective fun w : Fin (∑ c, a c) → Fin d =>
      (⟨∑ c, a c, latticePathOfWord w⟩ : Σ k : ℕ, Fin (k + 1) → Fin d → ℤ) :=
    sigma_mk_injective.comp latticePathOfWord_injective
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, card_wordsOf]

end EnumerativeCombinatorics
