/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Definitions

/-!
# Splicing lattice paths and the canonical intersection data (Section 2.7)

The weight sum of the `n`-paths of a given type and the path-switching map used in the proof of
Theorem 2.7.1 of Stanley, *Enumerative Combinatorics* Vol. 1. Lattice paths in `ℕ²` with steps
`(1, 0)` and `(0, -1)`, their weights, `n`-paths of a given type, the polynomials `h(m; γ, δ)` and
nonintersecting `n`-paths are in `EnumerativeCombinatorics.Definitions`.

A lattice path is a lattice path in the sense of Section 1.2 (`IsLatticePath`, with `d = 2`): a
pair `⟨k, v⟩` with `v : Fin (k + 1) → Fin 2 → ℤ` the vertices `v₀, …, v_k`; coordinate `0` is
`x` and coordinate `1` is `y`.

If `p` and `q` are lattice paths in `ℕ²` with steps `(1, 0)`, `(0, -1)` and the vertex number `s`
of `p` equals the vertex number `t` of `q`, then `splicePath p q s t` (follow `p` to that point,
then `q` to its end) is again such a path, starting where `p` starts and ending where `q` ends.
Together with the basic properties of `switchData`, these are the ingredients used to show that
the path-switching map sends an intersecting `n`-path of type `(u(α), β, γ, u(δ))` to one of type
`(v(α), β, γ, v(δ))` with `v = u ∘ (i j)`.

The weight of a lattice path is the product, over its steps, of a step weight (`x_j` for a
horizontal step at height `j`, and `1` otherwise). For the splice of `p` (up to its vertex `s`)
and `q` (from its vertex `t`) at a common vertex `p_s = q_t`, the steps are those of `p` before
`s` followed by those of `q` from `t` on, so the weight is the product of the corresponding
partial weights. This is the ingredient showing that path switching preserves the weight of an
`n`-path.

## Main definitions

* `EnumerativeCombinatorics.nPathsWeight`, `EnumerativeCombinatorics.splicePath`,
  `EnumerativeCombinatorics.switchData`, `EnumerativeCombinatorics.pathSwitch`: the weight sum
  `A(α, β, γ, δ)`, splicing, the canonical intersection data and the path-switching map.
* `pathVertexClamp p r`: the vertex number `r` of `p`, the last vertex if `r` is past the end.
* `pathStepWeight p r`: the weight of the step from vertex `r` to vertex `r + 1` of `p`.

## Main results

* `EnumerativeCombinatorics.switchData_spec_of_eq_some`: the data `(i, j, s, t)` of `switchData`
  satisfy `i ≠ j` and `(L i)_s = (L j)_t`.
* `EnumerativeCombinatorics.isRightDownPath_splicePath_of_meet`,
  `EnumerativeCombinatorics.splicePath_snd_zero`,
  `EnumerativeCombinatorics.splicePath_snd_last_of_meet`: splicing at a common point.
* `pathWeight_eq_prod_range_pathStepWeight`: `Λ(p)` is the product of its step weights.
* `pathWeight_splicePath`: the weight of a splice at a common vertex.
* `switchData_eq_some_basic`: the canonical intersection data name a common vertex of two
  distinct paths.

## References

* [Sta12] R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Section 2.7.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

/-- The weight sum `A(α, β, γ, δ) = ∑_{L ∈ A(α, β, γ, δ)} Λ(L)`. -/
@[enumerative_combinatorics "def_2_7_p246_A_weight"]
noncomputable def nPathsWeight {n : ℕ} (α β γ δ : Fin n → ℕ) : MvPolynomial ℕ ℤ :=
  ∑ᶠ L ∈ nPathsOfType α β γ δ, nPathWeight L

/-- The path that follows `p` up to its vertex number `s` and then follows `q` from its vertex
number `t` to its end. Vertex numbers beyond the end of a path mean its last vertex. -/
@[enumerative_combinatorics "def_2_7_p248_splice"]
def splicePath (p q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (s t : ℕ) :
    Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ :=
  ⟨s + (q.1 - t), fun r =>
    if (r : ℕ) ≤ s then p.2 ⟨min r p.1, Nat.lt_succ_of_le (min_le_right _ _)⟩
    else q.2 ⟨min (r - s + t) q.1, Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

open Classical in
/-- The canonical intersection data `(i, j, s, t)` of an intersecting `n`-path `L`: `i` is the
least index such that `L_i` meets some other path; `s` is the least vertex number of `L_i` whose
vertex `v` lies on some `L_k` with `k ≠ i` (the first point of `L_i` on another path); `j` is the
least `k ≠ i` with `v` on `L_k`; and `t` is the least vertex number of `L_j` whose vertex is `v`.
It is `none` when `L` is nonintersecting. -/
@[enumerative_combinatorics "def_2_7_p247_switch_data"]
noncomputable def switchData {n : ℕ} (L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :
    Option (Fin n × Fin n × ℕ × ℕ) :=
  if hL : IsIntersecting L then
    have hI : (univ.filter fun a => ∃ b, b ≠ a ∧ ∃ s t, (L a).2 s = (L b).2 t).Nonempty := by
      obtain ⟨a, b, hab, s, t, h⟩ := hL
      exact ⟨a, by simpa using ⟨b, Ne.symm hab, s, t, h⟩⟩
    let i := (univ.filter fun a => ∃ b, b ≠ a ∧ ∃ s t, (L a).2 s = (L b).2 t).min' hI
    have hS : (univ.filter fun s => ∃ b, b ≠ i ∧ ∃ t, (L i).2 s = (L b).2 t).Nonempty := by
      have hi := Finset.min'_mem _ hI
      simp only [mem_filter, mem_univ, true_and] at hi
      obtain ⟨b, hb, s, t, h⟩ := hi
      exact ⟨s, by simpa using ⟨b, hb, t, h⟩⟩
    let s := (univ.filter fun s => ∃ b, b ≠ i ∧ ∃ t, (L i).2 s = (L b).2 t).min' hS
    have hJ : (univ.filter fun b => b ≠ i ∧ ∃ t, (L i).2 s = (L b).2 t).Nonempty := by
      have hs := Finset.min'_mem _ hS
      simp only [mem_filter, mem_univ, true_and] at hs
      obtain ⟨b, hb, t, h⟩ := hs
      exact ⟨b, by simpa using ⟨hb, t, h⟩⟩
    let j := (univ.filter fun b => b ≠ i ∧ ∃ t, (L i).2 s = (L b).2 t).min' hJ
    have hT : (univ.filter fun t => (L j).2 t = (L i).2 s).Nonempty := by
      have hj := Finset.min'_mem _ hJ
      simp only [mem_filter, mem_univ, true_and] at hj
      obtain ⟨-, t, h⟩ := hj
      exact ⟨t, by simpa using h.symm⟩
    some (i, j, s, ((univ.filter fun t => (L j).2 t = (L i).2 s).min' hT : ℕ))
  else none

/-- The path-switching map `L ↦ L*` of the proof of Theorem 2.7.1: for an intersecting `n`-path
with canonical data `(i, j, s, t)` (first common point `v`), `L*_i` follows `L_i` to `v` and then
`L_j` to its end, `L*_j` follows `L_j` to `v` and then `L_i` to its end, and `L*_k = L_k` for
`k ≠ i, j`; a nonintersecting `n`-path is left unchanged. -/
@[enumerative_combinatorics "def_2_7_p247_switch"]
noncomputable def pathSwitch {n : ℕ} (L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :
    Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ :=
  match switchData L with
  | some (i, j, s, t) =>
    Function.update (Function.update L i (splicePath (L i) (L j) s t)) j
      (splicePath (L j) (L i) t s)
  | none => L

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

/-- The data `(i, j, s, t)` of `switchData L` satisfy `i ≠ j`, `s` and `t` are vertex numbers of
`L i` and `L j`, and the corresponding vertices coincide. -/
theorem switchData_spec_of_eq_some {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    {i j : Fin n} {s t : ℕ} (hd : switchData L = some (i, j, s, t)) :
    i ≠ j ∧ ∃ (hs : s ≤ (L i).1) (ht : t ≤ (L j).1),
      (L i).2 ⟨s, Nat.lt_succ_of_le hs⟩ = (L j).2 ⟨t, Nat.lt_succ_of_le ht⟩ := by
  unfold switchData at hd
  split_ifs at hd with hL
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hd
  generalize_proofs h1 h2 h3 h4
  have m3 := Finset.min'_mem _ h3
  have m4 := Finset.min'_mem _ h4
  simp only [mem_filter, mem_univ, true_and] at m3 m4
  exact ⟨fun h => m3.1 h.symm, Nat.le_of_lt_succ (Fin.is_lt _), Nat.le_of_lt_succ (Fin.is_lt _),
    m4.symm⟩

section Splice

variable {p q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} {s t : ℕ}

/-- The vertices of a splice: vertex `r` is vertex `r` of `p` for `r ≤ s`, and vertex
`r - s + t` of `q` afterwards (indices truncated at the ends of the paths). -/
theorem splicePath_snd_eq_ite (r : Fin ((splicePath p q s t).1 + 1)) :
    (splicePath p q s t).2 r =
      if (r : ℕ) ≤ s then p.2 ⟨min r p.1, Nat.lt_succ_of_le (min_le_right _ _)⟩
      else q.2 ⟨min (r - s + t) q.1, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
  rfl

/-- Splicing two right-down paths at a common point (vertex `s` of `p` equal to vertex `t` of
`q`) gives a right-down path. -/
theorem isRightDownPath_splicePath_of_meet (hp : IsRightDownPath p) (hq : IsRightDownPath q)
    (hs : s ≤ p.1) (ht : t ≤ q.1)
    (h : p.2 ⟨s, Nat.lt_succ_of_le hs⟩ = q.2 ⟨t, Nat.lt_succ_of_le ht⟩) :
    IsRightDownPath (splicePath p q s t) := by
  have k : ∀ {P : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}, IsRightDownPath P → ∀ a (ha : a < P.1)
      (x y : Fin (P.1 + 1)), (x : ℕ) = a + 1 → (y : ℕ) = a →
      P.2 x - P.2 y ∈ ({![1, 0], ![0, -1]} : Set (Fin 2 → ℤ)) := by
    intro P hP a ha x y hx hy
    obtain rfl : x = (⟨a, ha⟩ : Fin P.1).succ := Fin.ext hx
    obtain rfl : y = (⟨a, ha⟩ : Fin P.1).castSucc := Fin.ext hy
    exact hP.1 ⟨a, ha⟩
  refine ⟨fun r => ?_, fun r c => ?_⟩
  · have hr := r.is_lt
    change (r : ℕ) < s + (q.1 - t) at hr
    rw [splicePath_snd_eq_ite, splicePath_snd_eq_ite]
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : (r : ℕ) + 1 ≤ s
    · rw [if_pos h1, if_pos (by omega)]
      exact k hp r (by omega) _ _ (by simp; omega) (by simp; omega)
    · by_cases h2 : (r : ℕ) ≤ s
      · rw [if_neg h1, if_pos h2]
        have hrs : (r : ℕ) = s := by omega
        have e : p.2 ⟨min r p.1, Nat.lt_succ_of_le (min_le_right _ _)⟩ =
            q.2 ⟨t, Nat.lt_succ_of_le ht⟩ := by
          rw [← h]; exact congrArg p.2 (Fin.ext (by simp; omega))
        rw [e]
        exact k hq t (by omega) _ _ (by simp; omega) rfl
      · rw [if_neg h1, if_neg h2]
        exact k hq (r - s + t) (by omega) _ _ (by simp; omega) (by simp; omega)
  · simp only [splicePath]
    split_ifs
    · exact hp.2 _ c
    · exact hq.2 _ c

/-- The splice of `p` and `q` starts where `p` starts. -/
@[simp]
theorem splicePath_snd_zero : (splicePath p q s t).2 0 = p.2 0 := by
  simp only [splicePath, Fin.val_zero, zero_le, if_true, zero_min]
  rfl

/-- If vertex `s` of `p` equals vertex `t` of `q`, the splice of `p` and `q` ends where `q`
ends. -/
theorem splicePath_snd_last_of_meet (hs : s ≤ p.1) (ht : t ≤ q.1)
    (h : p.2 ⟨s, Nat.lt_succ_of_le hs⟩ = q.2 ⟨t, Nat.lt_succ_of_le ht⟩) :
    (splicePath p q s t).2 (Fin.last _) = q.2 (Fin.last q.1) := by
  simp only [splicePath, Fin.val_last]
  by_cases hqt : q.1 = t
  · rw [if_pos (by omega)]
    have e1 : (⟨min (s + (q.1 - t)) p.1, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
        Fin (p.1 + 1)) = ⟨s, Nat.lt_succ_of_le hs⟩ := by ext; simp; omega
    have e2 : Fin.last q.1 = ⟨t, Nat.lt_succ_of_le ht⟩ := by ext; simp; omega
    rw [e1, h, e2]
  · rw [if_neg (by omega)]
    exact congrArg q.2 (Fin.ext (by simp; omega))

end Splice

end EnumerativeCombinatorics

namespace EnumerativeCombinatorics

open Finset

/-- The vertex number `r` of a path `p`; vertex numbers beyond the end of `p` mean its last
vertex. -/
def pathVertexClamp (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (r : ℕ) : Fin 2 → ℤ :=
  p.2 ⟨min r p.1, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The weight of the step of `p` from vertex number `r` to vertex number `r + 1`: `x_j` if it
is a horizontal step `(i, j) → (i + 1, j)`, and `1` otherwise. -/
noncomputable def pathStepWeight (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (r : ℕ) :
    MvPolynomial ℕ ℤ :=
  if pathVertexClamp p (r + 1) - pathVertexClamp p r = ![1, 0] then
    MvPolynomial.X (pathVertexClamp p r 1).toNat
  else 1

/-- Within the path, the clamped vertex is the vertex itself. -/
lemma pathVertexClamp_of_le {p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} {r : ℕ} (hr : r ≤ p.1) :
    pathVertexClamp p r = p.2 ⟨r, Nat.lt_succ_of_le hr⟩ := by
  simp [pathVertexClamp, min_eq_left hr]

/-- Past the end of the path, the clamped vertex is its last vertex. -/
lemma pathVertexClamp_of_length_le {p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} {r : ℕ}
    (hr : p.1 ≤ r) : pathVertexClamp p r = p.2 (Fin.last p.1) := by
  simp [pathVertexClamp, min_eq_right hr, Fin.last]

/-- The clamped vertex at a vertex number of `p` is that vertex. -/
@[simp]
lemma pathVertexClamp_val (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (r : Fin (p.1 + 1)) :
    pathVertexClamp p r = p.2 r :=
  pathVertexClamp_of_le r.is_le

/-- The weight of a path is the product of the weights of its steps. -/
lemma pathWeight_eq_prod_range_pathStepWeight (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) :
    pathWeight p = ∏ r ∈ range p.1, pathStepWeight p r := by
  rw [pathWeight, prod_filter, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun r _ => ?_
  rw [pathStepWeight, pathVertexClamp_of_le r.isLt, pathVertexClamp_of_le r.isLt.le]
  rfl

/-- The vertices of a splice, in terms of the clamped vertices of its two pieces. -/
lemma pathVertexClamp_splicePath (p q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) (s t : ℕ) {r : ℕ}
    (hr : r ≤ s + (q.1 - t)) :
    pathVertexClamp (splicePath p q s t) r =
      if r ≤ s then pathVertexClamp p r else pathVertexClamp q (r - s + t) := by
  rw [pathVertexClamp_of_le (p := splicePath p q s t) hr]
  rfl

/-- The steps of a splice at a common vertex: those of `p` before `s`, then those of `q` from
`t` on. -/
lemma pathStepWeight_splicePath {p q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} {s t : ℕ}
    (hst : pathVertexClamp p s = pathVertexClamp q t) {r : ℕ} (hr : r < s + (q.1 - t)) :
    pathStepWeight (splicePath p q s t) r =
      if r < s then pathStepWeight p r else pathStepWeight q (r - s + t) := by
  unfold pathStepWeight
  rw [pathVertexClamp_splicePath p q s t hr.le, pathVertexClamp_splicePath p q s t hr]
  by_cases h : r < s
  · rw [if_pos h.le, if_pos (Nat.succ_le_of_lt h), if_pos h]
  · have hv : (if r ≤ s then pathVertexClamp p r else pathVertexClamp q (r - s + t)) =
        pathVertexClamp q (r - s + t) := by
      split_ifs with h'
      · rw [show r = s by omega, Nat.sub_self, Nat.zero_add, hst]
      · rfl
    rw [hv, if_neg (show ¬ r + 1 ≤ s by omega), if_neg h,
      show r + 1 - s + t = r - s + t + 1 by omega]

/-- The weight of a path is the weight of its steps before `s` times that of its steps from
`s` on. -/
lemma pathWeight_eq_mul_of_le (p : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ) {s : ℕ} (hs : s ≤ p.1) :
    pathWeight p = (∏ r ∈ range s, pathStepWeight p r) *
      ∏ r ∈ range (p.1 - s), pathStepWeight p (s + r) := by
  rw [pathWeight_eq_prod_range_pathStepWeight, ← prod_range_add, Nat.add_sub_cancel' hs]

/-- The weight of the splice of `p` (up to its vertex `s`) and `q` (from its vertex `t`) at a
common vertex `p_s = q_t`. -/
lemma pathWeight_splicePath {p q : Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ} {s t : ℕ}
    (hst : pathVertexClamp p s = pathVertexClamp q t) :
    pathWeight (splicePath p q s t) = (∏ r ∈ range s, pathStepWeight p r) *
      ∏ r ∈ range (q.1 - t), pathStepWeight q (t + r) := by
  rw [pathWeight_eq_prod_range_pathStepWeight]
  change ∏ r ∈ range (s + (q.1 - t)), _ = _
  rw [prod_range_add]
  congr 1
  · refine prod_congr rfl fun r hr => ?_
    have hr := mem_range.1 hr
    rw [pathStepWeight_splicePath hst (by omega), if_pos hr]
  · refine prod_congr rfl fun r hr => ?_
    have hr := mem_range.1 hr
    rw [pathStepWeight_splicePath hst (by omega), if_neg (by omega)]
    congr 1
    omega

/-- The basic properties of the canonical intersection data: if `switchData L = some (i, j, s, t)`
then `i ≠ j`, `s` and `t` are vertex numbers of `L_i` and `L_j`, and these vertices agree. -/
lemma switchData_eq_some_basic {n : ℕ} {L : Fin n → Σ k : ℕ, Fin (k + 1) → Fin 2 → ℤ}
    {i j : Fin n} {s t : ℕ} (h : switchData L = some (i, j, s, t)) :
    i ≠ j ∧ s ≤ (L i).1 ∧ t ≤ (L j).1 ∧ pathVertexClamp (L i) s = pathVertexClamp (L j) t := by
  unfold switchData at h
  split_ifs at h with hL
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  refine ⟨?_, Fin.is_le _, Fin.is_le _, ?_⟩
  · intro h
    exact (mem_filter.1 (min'_mem (univ.filter fun b => b ≠ _ ∧ _) _)).2.1 h.symm
  · rw [pathVertexClamp_val, pathVertexClamp_val]
    exact (mem_filter.1 (min'_mem (univ.filter fun t => _ = _) _)).2.symm

end EnumerativeCombinatorics
