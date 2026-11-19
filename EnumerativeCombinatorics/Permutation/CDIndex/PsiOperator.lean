/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import EnumerativeCombinatorics.Permutation.CDIndex.MinMaxTree

/-!
# The operators `ψ_i` and `M`-equivalence

Section 1.6.3 of Stanley, *Enumerative Combinatorics* Vol. 1 (pp. 58-59): `ψ_i` is a cyclic
shift of the block of `w i` in `M(w)`, it preserves the shape of `M(w)`, is an involution, and
the `ψ_i` commute; the `M`-equivalence class `[w]` of `w` and its size `2^{n - ι(w)}`
(Fact 1); the effect of `ψ_i` on descent sets (Fact 2); and the `cd`-word `Φ_w`.
-/

@[expose] public section

namespace EnumerativeCombinatorics

open Finset

variable {n : ℕ}

/-! ### `ψ_i` as a cyclic shift -/

/-- The set `R_i(w)` of the definition of `ψ_i`, as elements of `Fin n`: the letter `w i` and the
labels of its right subtree in `M(w)`. -/
def rightBlock (w : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun v => v.val + 1 ∈ rightLabels ((w i).val + 1) (minMaxTree (permWord w))

/-- The shift `κ_{i,w}` of the definition of `ψ_i`. -/
def psiShift (w : Equiv.Perm (Fin n)) (i : Fin n) : Equiv.Perm (Fin n) :=
  blockShift (rightBlock w i) (w i)

/-- `ψ_i w = κ_{i,w} w`. -/
theorem psi_eq_psiShift_mul (w : Equiv.Perm (Fin n)) (i : Fin n) :
    psi w i = psiShift w i * w := by
  unfold psi psiShift rightBlock rightLabels blockShift blockCycle
  split
  · simp
  · simp only
    split_ifs <;> rfl

/-- `κ_{i,w}` is the block shift of `R_i(w)` at the letter `w i`. -/
theorem psiShift_def (w : Equiv.Perm (Fin n)) (i : Fin n) :
    psiShift w i = blockShift (rightBlock w i) (w i) := rfl

/-- `v ∈ R_i(w)` if and only if the label `v + 1` lies in the right block of `w i + 1` in
`M(w)`. -/
theorem mem_rightBlock_iff {w : Equiv.Perm (Fin n)} {i v : Fin n} :
    v ∈ rightBlock w i ↔ v.val + 1 ∈ rightLabels ((w i).val + 1) (minMaxTree (permWord w)) := by
  simp [rightBlock]

/-- Every label in `rightLabels x t` is a label of `t`. -/
theorem rightLabels_subset (x : ℕ) (t : BinaryTree ℕ) : ∀ u ∈ rightLabels x t, u ∈ symmOrder t := by
  intro u hu
  unfold rightLabels at hu
  split at hu
  · simp at hu
  · rename_i a l r h
    exact (subtreeAt_eq_node h).2.subset
      (by simp only [symmOrder, List.mem_append]; exact Or.inr hu)

/-- Every label in a right block of `M(w)` has the form `v + 1` for some `v : Fin n`. -/
theorem exists_eq_succ_of_mem_rightLabels {w : Equiv.Perm (Fin n)} {x u : ℕ}
    (hu : u ∈ rightLabels x (minMaxTree (permWord w))) : ∃ v : Fin n, u = v.val + 1 :=
  exists_eq_succ_of_mem_permWord (by
    have := rightLabels_subset _ _ u hu
    rwa [symmOrder_minMaxTree (permWord_nodup w)] at this)

/-- For every `v : Fin n`, the label `v + 1` is a label of `M(w)`. -/
theorem succ_mem_symmOrder_minMaxTree (w : Equiv.Perm (Fin n)) (v : Fin n) :
    v.val + 1 ∈ symmOrder (minMaxTree (permWord w)) := by
  rw [symmOrder_minMaxTree (permWord_nodup w)]
  exact succ_mem_permWord w v

/-- The labels of `M(w)` are distinct. -/
theorem nodup_symmOrder_minMaxTree (w : Equiv.Perm (Fin n)) :
    (symmOrder (minMaxTree (permWord w))).Nodup := by
  rw [symmOrder_minMaxTree (permWord_nodup w)]
  exact permWord_nodup w

/-- The block of the letter `w i` of `w` (see `exists_block`). -/
theorem exists_block_permWord (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ A P Q C, permWord w = A ++ P ++ ((w i).val + 1) :: Q ++ C ∧
      subtreeAt ((w i).val + 1) (minMaxTree (permWord w)) =
        .node ((w i).val + 1) (minMaxTree P) (minMaxTree Q) ∧
      IsExtremeIn (P ++ ((w i).val + 1) :: Q) ((w i).val + 1) ∧
      (∀ u ∈ P, ¬ IsExtremeIn (P ++ ((w i).val + 1) :: Q) u) ∧
      (∀ a ∈ A.getLast?, (∀ u ∈ P ++ ((w i).val + 1) :: Q, u < a) ∨
        (∀ u ∈ P ++ ((w i).val + 1) :: Q, a < u)) ∧
      (∀ c ∈ C.head?, (∀ u ∈ P ++ ((w i).val + 1) :: Q, u < c) ∨
        (∀ u ∈ P ++ ((w i).val + 1) :: Q, c < u)) :=
  exists_block (permWord_nodup w) (succ_mem_permWord w (w i))

/-- If the subtree of `w i + 1` in `M(w)` is `M(P) (w i + 1) M(Q)`, then `v ∈ R_i(w)` if and only
if `v + 1 ∈ (w i + 1) :: Q`. -/
theorem mem_rightBlock_iff_of_subtreeAt {w : Equiv.Perm (Fin n)} {i v : Fin n} {P Q : List ℕ}
    (hs : subtreeAt ((w i).val + 1) (minMaxTree (permWord w)) =
      .node ((w i).val + 1) (minMaxTree P) (minMaxTree Q)) (hQ : Q.Nodup) :
    v ∈ rightBlock w i ↔ v.val + 1 ∈ ((w i).val + 1) :: Q := by
  rw [mem_rightBlock_iff, rightLabels_of_subtreeAt hs, symmOrder_minMaxTree hQ]

/-- The letter `w i` belongs to `R_i(w)`. -/
theorem self_mem_rightBlock (w : Equiv.Perm (Fin n)) (i : Fin n) : w i ∈ rightBlock w i := by
  obtain ⟨lt, rt, h, -⟩ := exists_subtreeAt_eq (succ_mem_symmOrder_minMaxTree w (w i))
  rw [mem_rightBlock_iff, rightLabels_of_subtreeAt h]
  exact List.mem_cons_self

/-- The letter `w i` is extreme (the least or the greatest element) in `R_i(w)`. -/
theorem isExtremeFin_rightBlock (w : Equiv.Perm (Fin n)) (i : Fin n) :
    IsExtremeFin (rightBlock w i) (w i) := by
  obtain ⟨A, P, Q, C, hL, hs, hext, -⟩ := exists_block_permWord w i
  have hnd := permWord_nodup w
  rw [hL] at hnd
  have hQ : Q.Nodup :=
    ((hnd.sublist (List.sublist_append_left _ _)).sublist (List.sublist_append_right _ _)).of_cons
  rcases hext with h | h
  · refine Or.inl fun v hv => Fin.le_def.2 ?_
    have := h _ (List.mem_append_right _ ((mem_rightBlock_iff_of_subtreeAt hs hQ).1 hv))
    omega
  · refine Or.inr fun v hv => Fin.le_def.2 ?_
    have := h _ (List.mem_append_right _ ((mem_rightBlock_iff_of_subtreeAt hs hQ).1 hv))
    omega

/-- The relabelling `M(κ ∘ w) = κ ∘ M(w)` for `κ = κ_{i,w}`. -/
theorem minMaxTree_psiShift_mul (w : Equiv.Perm (Fin n)) (i : Fin n) :
    minMaxTree (permWord (psiShift w i * w)) =
      (minMaxTree (permWord w)).map (liftPerm (psiShift w i)) := by
  obtain ⟨lt, rt, hsub, hinf⟩ := exists_subtreeAt_eq (succ_mem_symmOrder_minMaxTree w (w i))
  have hR := rightLabels_of_subtreeAt hsub
  have hndT := nodup_symmOrder_minMaxTree w
  have hnd : (((w i).val + 1) :: symmOrder rt).Nodup :=
    (hndT.sublist hinf.sublist).sublist (List.sublist_append_right _ _)
  have hmemV : ∀ v : Fin n, v ∈ rightBlock w i ↔ v.val + 1 ∈ ((w i).val + 1) :: symmOrder rt :=
    fun v => by rw [mem_rightBlock_iff, hR]
  have hletter : ∀ u ∈ ((w i).val + 1) :: symmOrder rt, ∃ v : Fin n, u = v.val + 1 :=
    fun u hu => exists_eq_succ_of_mem_rightLabels (hR ▸ hu)
  have hself := self_mem_rightBlock w i
  have hext := isExtremeFin_rightBlock w i
  rw [permWord_mul]
  refine minMaxTree_map_of_shift (permWord_nodup w) hsub ?_ ?_ ?_
  · intro u hu
    by_cases hb : 0 < u ∧ u ≤ n
    · obtain ⟨v, rfl⟩ : ∃ v : Fin n, u = v.val + 1 := ⟨⟨u - 1, by omega⟩, by simp; omega⟩
      rw [liftPerm_apply_succ, psiShift_def,
        blockShift_apply_of_notMem (fun h => hu ((hmemV v).1 h))]
    · exact liftPerm_apply_of_not hb
  · intro u hu u' hu' hlt
    obtain ⟨v, rfl⟩ := hletter u (List.mem_cons_of_mem _ hu)
    obtain ⟨v', rfl⟩ := hletter u' (List.mem_cons_of_mem _ hu')
    have hv : v ∈ (rightBlock w i).erase (w i) := Finset.mem_erase.2
      ⟨fun e => (List.nodup_cons.1 hnd).1 (by rw [← e]; exact hu),
        (hmemV v).2 (List.mem_cons_of_mem _ hu)⟩
    have hv' : v' ∈ (rightBlock w i).erase (w i) := Finset.mem_erase.2
      ⟨fun e => (List.nodup_cons.1 hnd).1 (by rw [← e]; exact hu'),
        (hmemV v').2 (List.mem_cons_of_mem _ hu')⟩
    have hvv : v < v' := Fin.lt_def.2 (by omega)
    have := strictMonoOn_blockShift hself hext (Finset.mem_coe.2 hv) (Finset.mem_coe.2 hv') hvv
    rw [liftPerm_apply_succ, liftPerm_apply_succ, psiShift_def]
    exact Nat.succ_lt_succ (Fin.lt_def.1 this)
  · rw [liftPerm_apply_succ, psiShift_def]
    rcases isExtremeFin_blockShift_apply_self hself hext with h | h
    · refine Or.inl fun u hu => ?_
      obtain ⟨v, rfl⟩ := hletter u hu
      have := h v ((hmemV v).2 hu)
      rw [Fin.le_def] at this; omega
    · refine Or.inr fun u hu => ?_
      obtain ⟨v, rfl⟩ := hletter u hu
      have := h v ((hmemV v).2 hu)
      rw [Fin.le_def] at this; omega

/-- `ψ_i` does not change the shape of the min-max tree: `ψ_i M(w) = M(ψ_i w)`. -/
@[enumerative_combinatorics "lem_1_6_p58_psi_shape"]
theorem minMaxTree_psi_shape (w : Equiv.Perm (Fin n)) (i : Fin n) :
    (minMaxTree (permWord (psi w i))).map (fun _ => ()) =
      (minMaxTree (permWord w)).map fun _ => () := by
  rw [psi_eq_psiShift_mul, minMaxTree_psiShift_mul, map_map_binaryTree]

/-- After relabelling the min-max tree by `σ`, the sets `R_j` are the images by `σ`. -/
theorem rightBlock_mul_of_minMaxTree {w σ : Equiv.Perm (Fin n)}
    (h : minMaxTree (permWord (σ * w)) = (minMaxTree (permWord w)).map (liftPerm σ)) (j : Fin n) :
    rightBlock (σ * w) j = (rightBlock w j).image σ := by
  ext v
  rw [mem_rightBlock_iff, h, Equiv.Perm.mul_apply, ← liftPerm_apply_succ,
    rightLabels_map (liftPerm σ).injective, Finset.mem_image]
  constructor
  · intro hv
    obtain ⟨u, hu, hu'⟩ := List.mem_map.1 hv
    obtain ⟨v', rfl⟩ := exists_eq_succ_of_mem_rightLabels hu
    rw [liftPerm_apply_succ] at hu'
    exact ⟨v', mem_rightBlock_iff.2 hu, Fin.ext (by simpa using hu')⟩
  · rintro ⟨v', hv', rfl⟩
    exact List.mem_map.2 ⟨_, mem_rightBlock_iff.1 hv', liftPerm_apply_succ _ _⟩

/-- `R_j(κ_{i,w} w)` is the image of `R_j(w)` under `κ_{i,w}`. -/
theorem rightBlock_psiShift_mul (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    rightBlock (psiShift w i * w) j = (rightBlock w j).image (psiShift w i) :=
  rightBlock_mul_of_minMaxTree (minMaxTree_psiShift_mul w i) j

/-- Each `ψ_i` is an involution. -/
@[simp, enumerative_combinatorics "lem_1_6_p58_psi_involutive"]
theorem psi_psi (w : Equiv.Perm (Fin n)) (i : Fin n) : psi (psi w i) i = w := by
  rw [psi_eq_psiShift_mul w i, psi_eq_psiShift_mul, psiShift, rightBlock_psiShift_mul,
    psiShift, image_blockShift, Equiv.Perm.mul_apply,
    blockShift_blockShift_apply_self (self_mem_rightBlock w i) (isExtremeFin_rightBlock w i),
    inv_mul_cancel_left]

/-- Laminarity of the sets `R_i(w)`. -/
theorem rightBlock_laminar (w : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (∀ v ∈ rightBlock w i, v ∉ rightBlock w j) ∨
      (∀ v ∈ rightBlock w j, v ∈ rightBlock w i ∧ v ≠ w i) ∨
      (∀ v ∈ rightBlock w i, v ∈ rightBlock w j ∧ v ≠ w j) := by
  have hxy : (w i).val + 1 ≠ (w j).val + 1 := fun h =>
    hij (w.injective (Fin.ext (by simpa using h)))
  rcases rightLabels_laminar (nodup_symmOrder_minMaxTree w) (succ_mem_symmOrder_minMaxTree w (w i))
    (succ_mem_symmOrder_minMaxTree w (w j)) hxy with h | h | h
  · exact Or.inl fun v hv hv' => h _ (mem_rightBlock_iff.1 hv) (mem_rightBlock_iff.1 hv')
  · refine Or.inr (Or.inl fun v hv => ?_)
    obtain ⟨h1, h2⟩ := h _ (mem_rightBlock_iff.1 hv)
    exact ⟨mem_rightBlock_iff.2 h1, fun e => h2 (by rw [e])⟩
  · refine Or.inr (Or.inr fun v hv => ?_)
    obtain ⟨h1, h2⟩ := h _ (mem_rightBlock_iff.1 hv)
    exact ⟨mem_rightBlock_iff.2 h1, fun e => h2 (by rw [e])⟩

/-- `ψ_i ψ_j w = ψ_j ψ_i w` when `R_j ⊆ R_i ∖ {w i}`. -/
theorem psi_comm_of_subset (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : ∀ v ∈ rightBlock w j, v ∈ rightBlock w i ∧ v ≠ w i) :
    psi (psi w j) i = psi (psi w i) j := by
  have hwi : w i ∉ rightBlock w j := fun hv => (h _ hv).2 rfl
  have e1 : psi (psi w j) i = psiShift w i * psiShift w j * w := by
    rw [psi_eq_psiShift_mul w j, psi_eq_psiShift_mul, psiShift_def (psiShift w j * w),
      rightBlock_psiShift_mul, Equiv.Perm.mul_apply, psiShift_def w j,
      blockShift_apply_of_notMem hwi, image_eq_of_mapsTo, ← psiShift, mul_assoc]
    intro v hv
    by_cases hvj : v ∈ rightBlock w j
    · exact (h _ (blockShift_mem hvj)).1
    · rwa [blockShift_apply_of_notMem hvj]
  have hmono : StrictMonoOn (psiShift w i) ↑(rightBlock w j) :=
    (strictMonoOn_blockShift (self_mem_rightBlock w i) (isExtremeFin_rightBlock w i)).mono
      fun v hv => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨(h v hv).2, (h v hv).1⟩)
  have e2 : psi (psi w i) j = psiShift w i * psiShift w j * w := by
    rw [psi_eq_psiShift_mul w i, psi_eq_psiShift_mul, psiShift_def (psiShift w i * w),
      rightBlock_psiShift_mul, Equiv.Perm.mul_apply,
      blockShift_image _ hmono (self_mem_rightBlock w j), ← psiShift]
    group
  rw [e1, e2]

/-- The operators `ψ_i` commute. -/
@[enumerative_combinatorics "lem_1_6_p58_psi_comm"]
theorem psi_comm (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    psi (psi w j) i = psi (psi w i) j := by
  by_cases hij : i = j
  · rw [hij]
  rcases rightBlock_laminar w hij with h | h | h
  · have hfix : ∀ {k l : Fin n}, (∀ v ∈ rightBlock w k, v ∉ rightBlock w l) →
        psi (psi w l) k = psiShift w k * psiShift w l * w := by
      intro k l hkl
      rw [psi_eq_psiShift_mul w l, psi_eq_psiShift_mul, psiShift_def (psiShift w l * w),
        rightBlock_psiShift_mul, Equiv.Perm.mul_apply, psiShift_def w l,
        blockShift_apply_of_notMem (hkl _ (self_mem_rightBlock w k)), image_eq_of_mapsTo,
        ← psiShift, mul_assoc]
      intro v hv
      rwa [blockShift_apply_of_notMem (hkl v hv)]
    rw [hfix h, hfix fun v hv hv' => h v hv' hv]
    have hd : (psiShift w i).Disjoint (psiShift w j) := by
      intro v
      by_cases hv : v ∈ rightBlock w i
      · exact Or.inr (blockShift_apply_of_notMem (h v hv))
      · exact Or.inl (blockShift_apply_of_notMem hv)
    rw [hd.commute.eq]
  · exact psi_comm_of_subset w h
  · exact (psi_comm_of_subset w h).symm

open Classical in
/-- The `M`-equivalence class `[w]`: the permutations obtained from `w` by a sequence of the
operators `ψ_i`. -/
@[enumerative_combinatorics "def_1_6_p58_m_equiv"]
noncomputable def mClass (w : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun v => Relation.ReflTransGen (fun x y => ∃ i, y = psi x i) w v

/-! ### Products of the operators `ψ_i` -/

/-- The operators `ψ_p` commute with one another. -/
instance psi_leftCommutative :
    LeftCommutative (fun (p : Fin n) (v : Equiv.Perm (Fin n)) => psi v p) :=
  ⟨fun a b v => psi_comm v a b⟩

/-- `ψ_Z w`: the operators `ψ_z`, `z ∈ Z`, applied to `w` (in any order, by `psi_comm`). -/
def psiFold (w : Equiv.Perm (Fin n)) (Z : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  Z.val.foldr (fun p v => psi v p) w

/-- `ψ_∅ w = w`. -/
@[simp]
theorem psiFold_empty (w : Equiv.Perm (Fin n)) : psiFold w ∅ = w := rfl

/-- `ψ_{Z ∪ {p}} w = ψ_p (ψ_Z w)` for `p ∉ Z`. -/
theorem psiFold_insert (w : Equiv.Perm (Fin n)) {p : Fin n} {Z : Finset (Fin n)} (hp : p ∉ Z) :
    psiFold w (insert p Z) = psi (psiFold w Z) p := by
  simp only [psiFold, Finset.insert_val_of_notMem hp, Multiset.foldr_cons]

/-- `ψ_p (ψ_Z w) = ψ_{Z ∆ {p}} w`. -/
theorem psi_psiFold (w : Equiv.Perm (Fin n)) (Z : Finset (Fin n)) (p : Fin n) :
    psi (psiFold w Z) p = psiFold w (symmDiff Z {p}) := by
  by_cases hp : p ∈ Z
  · have e : symmDiff Z {p} = Z.erase p := by
      ext q; by_cases hq : q = p <;> simp [Finset.mem_symmDiff, hq, hp]
    rw [e]
    conv_lhs => rw [← Finset.insert_erase hp]
    rw [psiFold_insert w (Finset.notMem_erase p Z), psi_psi]
  · have e : symmDiff Z {p} = insert p Z := by
      ext q; by_cases hq : q = p <;> simp [Finset.mem_symmDiff, hq, hp]
    rw [e, psiFold_insert w hp]

/-- `ψ_Y (ψ_Z w) = ψ_{Z ∆ Y} w`. -/
theorem psiFold_psiFold (w : Equiv.Perm (Fin n)) (Z Y : Finset (Fin n)) :
    psiFold (psiFold w Z) Y = psiFold w (symmDiff Z Y) := by
  induction Y using Finset.induction_on with
  | empty => rw [psiFold_empty, ← Finset.bot_eq_empty, symmDiff_bot]
  | insert p Y hpY ih =>
    have e : insert p Y = symmDiff Y {p} := by
      ext q; by_cases hq : q = p <;> simp [Finset.mem_symmDiff, hq, hpY]
    rw [psiFold_insert _ hpY, ih, psi_psiFold, e, symmDiff_assoc]

/-- `v = σ w` and `M(v) = σ M(w)` for some `σ`: this holds for every `v ∈ [w]`. -/
def IsRelabelling (w v : Equiv.Perm (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), v = σ * w ∧
    minMaxTree (permWord v) = (minMaxTree (permWord w)).map (liftPerm σ)

/-- Every permutation is a relabelling of itself. -/
theorem isRelabelling_refl (w : Equiv.Perm (Fin n)) : IsRelabelling w w :=
  ⟨1, by simp, by rw [liftPerm_one]; exact (map_eq_self_of_forall fun _ _ => rfl).symm⟩

/-- If `v` is a relabelling of `w`, then so is `ψ_p v`. -/
theorem IsRelabelling.apply_psi {w v : Equiv.Perm (Fin n)} (h : IsRelabelling w v) (p : Fin n) :
    IsRelabelling w (psi v p) := by
  obtain ⟨σ, rfl, hσ⟩ := h
  refine ⟨psiShift (σ * w) p * σ, by rw [psi_eq_psiShift_mul, mul_assoc], ?_⟩
  rw [psi_eq_psiShift_mul, minMaxTree_psiShift_mul, hσ, map_map_binaryTree, liftPerm_mul]
  rfl

/-- `ψ_p` fixes `v ∈ [w]` when `R_p(w)` is a single letter. -/
theorem IsRelabelling.psi_eq_self {w v : Equiv.Perm (Fin n)} (h : IsRelabelling w v) {p : Fin n}
    (hp : (rightBlock w p).card ≤ 1) : psi v p = v := by
  obtain ⟨σ, rfl, hσ⟩ := h
  rw [psi_eq_psiShift_mul, psiShift_def, rightBlock_mul_of_minMaxTree hσ,
    blockShift_eq_one_of_card_le_one (Finset.card_image_le.trans hp), one_mul]

/-- `ψ_p` does not change the letter of `v ∈ [w]` at a position outside the block of `p`. -/
theorem IsRelabelling.psi_apply_of_notMem {w v : Equiv.Perm (Fin n)} (h : IsRelabelling w v)
    {p q : Fin n} (hq : w q ∉ rightBlock w p) : psi v p q = v q := by
  obtain ⟨σ, rfl, hσ⟩ := h
  rw [psi_eq_psiShift_mul, psiShift_def, rightBlock_mul_of_minMaxTree hσ, Equiv.Perm.mul_apply,
    blockShift_apply_of_notMem]
  rw [Equiv.Perm.mul_apply]
  exact fun hm => hq (σ.injective.mem_finset_image.1 hm)

/-- `ψ_p` changes the letter at position `p` when `R_p(w)` has two elements or more. -/
theorem IsRelabelling.psi_apply_self_ne {w v : Equiv.Perm (Fin n)} (h : IsRelabelling w v)
    {p : Fin n} (hp : 2 ≤ (rightBlock w p).card) : psi v p p ≠ v p := by
  rw [psi_eq_psiShift_mul, Equiv.Perm.mul_apply, psiShift_def]
  refine blockShift_apply_self_ne (self_mem_rightBlock v p) (isExtremeFin_rightBlock v p) ?_
  obtain ⟨σ, rfl, hσ⟩ := h
  rwa [rightBlock_mul_of_minMaxTree hσ, Finset.card_image_of_injective _ σ.injective]

/-- `v ∈ [w]` if and only if `v` is obtained from `w` by a finite sequence of operators
`ψ_i`. -/
theorem mem_mClass_iff_reflTransGen {w v : Equiv.Perm (Fin n)} :
    v ∈ mClass w ↔ Relation.ReflTransGen (fun x y => ∃ i, y = psi x i) w v := by
  simp [mClass]

/-- `ψ_Z w ∈ [w]` for every `Z`. -/
theorem psiFold_mem_mClass (w : Equiv.Perm (Fin n)) (Z : Finset (Fin n)) :
    psiFold w Z ∈ mClass w := by
  rw [mem_mClass_iff_reflTransGen]
  induction Z using Finset.induction_on with
  | empty => exact Relation.ReflTransGen.refl
  | insert p Z hpZ ih =>
    rw [psiFold_insert w hpZ]
    exact ih.tail ⟨p, rfl⟩

/-- `ψ_Z w` is a relabelling of `w` for every `Z`. -/
theorem isRelabelling_psiFold (w : Equiv.Perm (Fin n)) (Z : Finset (Fin n)) :
    IsRelabelling w (psiFold w Z) := by
  induction Z using Finset.induction_on with
  | empty => exact isRelabelling_refl w
  | insert p Z hpZ ih =>
    rw [psiFold_insert w hpZ]
    exact ih.apply_psi p

/-! ### Internal vertices of `M(w)` -/

/-- In a tree with distinct labels, the number of internal vertices is the number of labels
whose vertex has at least one child. -/
theorem numInternal_eq_countP_childPattern (t : BinaryTree ℕ) (hnd : (symmOrder t).Nodup) :
    numInternal t = (symmOrder t).countP fun a => childPattern a t ≠ some (false, false) := by
  induction t with
  | nil => rfl
  | node b l r ihl ihr =>
    have hnd' := hnd
    simp only [symmOrder, List.nodup_append, List.nodup_cons, List.mem_cons] at hnd'
    obtain ⟨hl, ⟨hbr, hr⟩, hdisj⟩ := hnd'
    have el : (symmOrder l).countP (fun a => childPattern a (.node b l r) ≠ some (false, false)) =
        (symmOrder l).countP (fun a => childPattern a l ≠ some (false, false)) := by
      apply List.countP_congr
      intro a ha
      have hba : b ≠ a := fun e => hdisj a ha a (Or.inl e.symm) rfl
      rw [childPattern_eq_rootPattern, subtreeAt_node_left hba ha, ← childPattern_eq_rootPattern]
    have er : (symmOrder r).countP (fun a => childPattern a (.node b l r) ≠ some (false, false)) =
        (symmOrder r).countP (fun a => childPattern a r ≠ some (false, false)) := by
      apply List.countP_congr
      intro a ha
      have hba : b ≠ a := fun e => hbr (e ▸ ha)
      have hal : a ∉ symmOrder l := fun h => hdisj a h a (Or.inr ha) rfl
      rw [childPattern_eq_rootPattern, subtreeAt_node_right hba hal,
        ← childPattern_eq_rootPattern]
    simp only [symmOrder, List.countP_append, List.countP_cons, el, er, numInternal,
      ← ihl hl, ← ihr hr]
    cases l <;> cases r <;> simp [childPattern] <;> omega

/-- If no letter of `P` is extreme in `P ++ L` and `L ≠ []`, then the least and the greatest
letters of `P ++ L` lie in `L`. -/
theorem exists_min_max_mem_of_forall_not_isExtremeIn {P L : List ℕ} (hL : L ≠ [])
    (hfirst : ∀ u ∈ P, ¬ IsExtremeIn (P ++ L) u) :
    (∃ m ∈ L, ∀ b ∈ P ++ L, m ≤ b) ∧ ∃ M ∈ L, ∀ b ∈ P ++ L, b ≤ M := by
  have hne : P ++ L ≠ [] := by simp [hL]
  obtain ⟨m, hm, hmin⟩ := exists_min_mem hne
  obtain ⟨M, hM, hmax⟩ := exists_max_mem hne
  refine ⟨⟨m, ?_, hmin⟩, M, ?_, hmax⟩
  · rcases List.mem_append.1 hm with h | h
    · exact absurd (Or.inl hmin) (hfirst m h)
    · exact h
  · rcases List.mem_append.1 hM with h | h
    · exact absurd (Or.inr hmax) (hfirst M h)
    · exact h

/-- If `P ≠ []`, `x` is extreme in `P ++ x :: Q` and no letter of `P` is, then `Q ≠ []`: a
vertex of a min-max tree with a left successor also has a right successor. -/
theorem ne_nil_of_ne_nil_of_isExtremeIn {P Q : List ℕ} {x : ℕ} (hP : P ≠ [])
    (hext : IsExtremeIn (P ++ x :: Q) x) (hfirst : ∀ u ∈ P, ¬ IsExtremeIn (P ++ x :: Q) u) :
    Q ≠ [] := by
  rintro rfl
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil P hP
  obtain ⟨⟨m, hm, hmin⟩, M, hM, hmax⟩ :=
    exists_min_max_mem_of_forall_not_isExtremeIn (List.cons_ne_nil x []) hfirst
  rw [List.mem_singleton] at hm hM
  subst hm hM
  have hu' : u ∈ P ++ [M] := List.mem_append_left _ hu
  exact hfirst u hu (by rwa [le_antisymm (hmax u hu') (hmin u hu')])

/-- The size of `R_p(w)` is the number of labels in the right block of `w p + 1` in `M(w)`. -/
theorem card_rightBlock (w : Equiv.Perm (Fin n)) (p : Fin n) :
    (rightBlock w p).card = (rightLabels ((w p).val + 1) (minMaxTree (permWord w))).length := by
  have hndT := nodup_symmOrder_minMaxTree w
  obtain ⟨lt, rt, hsub, hinf⟩ := exists_subtreeAt_eq (succ_mem_symmOrder_minMaxTree w (w p))
  have hnd : (rightLabels ((w p).val + 1) (minMaxTree (permWord w))).Nodup := by
    rw [rightLabels_of_subtreeAt hsub]
    exact (hndT.sublist hinf.sublist).sublist (List.sublist_append_right _ _)
  let e : Fin n ↪ ℕ := ⟨fun v => v.val + 1, fun a b h => Fin.ext (by simpa using h)⟩
  have hmap : (rightBlock w p).map e =
      (rightLabels ((w p).val + 1) (minMaxTree (permWord w))).toFinset := by
    ext u
    simp only [Finset.mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_rightBlock_iff.1 hv
    · intro hu
      obtain ⟨v, rfl⟩ := exists_eq_succ_of_mem_rightLabels hu
      exact ⟨v, mem_rightBlock_iff.2 hu, rfl⟩
  rw [← Finset.card_map e, hmap, List.toFinset_card_of_nodup hnd]

/-- In `M(w)` the vertex `w p` is internal iff `R_p(w)` has two elements or more. -/
theorem childPattern_ne_iff (w : Equiv.Perm (Fin n)) (p : Fin n) :
    childPattern ((w p).val + 1) (minMaxTree (permWord w)) ≠ some (false, false) ↔
      2 ≤ (rightBlock w p).card := by
  obtain ⟨A, P, Q, C, hL, hs, hext, hfirst, -⟩ := exists_block_permWord w p
  have hnd := permWord_nodup w
  rw [hL] at hnd
  have hP : P.Nodup :=
    ((hnd.sublist (List.sublist_append_left _ _)).sublist (List.sublist_append_left _ _)).sublist
      (List.sublist_append_right _ _)
  have hQ : Q.Nodup :=
    ((hnd.sublist (List.sublist_append_left _ _)).sublist (List.sublist_append_right _ _)).of_cons
  rw [card_rightBlock, rightLabels_of_subtreeAt hs, symmOrder_minMaxTree hQ,
    childPattern_eq_rootPattern, hs]
  rcases eq_or_ne P [] with rfl | hP'
  · rcases eq_or_ne Q [] with rfl | hQ'
    · simp [rootPattern, minMaxTree_nil]
    · obtain ⟨q, Q', rfl⟩ := List.exists_cons_of_ne_nil hQ'
      rw [(minMaxTree_eq_nil_iff hP).2 rfl]
      have : minMaxTree (q :: Q') ≠ .nil := fun h => hQ' ((minMaxTree_eq_nil_iff hQ).1 h)
      revert this
      cases minMaxTree (q :: Q') <;> simp [rootPattern]
  · have hQ' := ne_nil_of_ne_nil_of_isExtremeIn hP' hext hfirst
    obtain ⟨q, Q', rfl⟩ := List.exists_cons_of_ne_nil hQ'
    have h1 : minMaxTree P ≠ .nil := fun h => hP' ((minMaxTree_eq_nil_iff hP).1 h)
    have h2 : minMaxTree (q :: Q') ≠ .nil := fun h => hQ' ((minMaxTree_eq_nil_iff hQ).1 h)
    revert h1 h2
    cases minMaxTree P <;> cases minMaxTree (q :: Q') <;> simp [rootPattern]

/-- The number of internal vertices of `M(w)` is the number of positions `p` with
`|R_p(w)| ≥ 2`. -/
theorem numInternal_minMaxTree_eq (w : Equiv.Perm (Fin n)) :
    numInternal (minMaxTree (permWord w)) =
      (univ.filter fun p => 2 ≤ (rightBlock w p).card).card := by
  have hndT := nodup_symmOrder_minMaxTree w
  rw [numInternal_eq_countP_childPattern _ hndT]
  have e : symmOrder (minMaxTree (permWord w)) = List.ofFn fun q => (w q).val + 1 :=
    symmOrder_minMaxTree (permWord_nodup w)
  rw [e, countP_ofFn_bool]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact childPattern_ne_iff w p

/-- The class `[w]` consists of the permutations `ψ_Z w` for sets `Z` of positions `p` with
`|R_p(w)| ≥ 2`. -/
theorem mClass_eq_image_psiFold (w : Equiv.Perm (Fin n)) :
    mClass w = (univ.filter fun p => 2 ≤ (rightBlock w p).card).powerset.image (psiFold w) := by
  ext v
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · rw [mem_mClass_iff_reflTransGen] at hv
    induction hv with
    | refl => exact Finset.mem_image.2 ⟨∅, Finset.empty_mem_powerset _, psiFold_empty w⟩
    | tail _ hyz ih =>
      obtain ⟨p, rfl⟩ := hyz
      obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.1 ih
      by_cases hp : 2 ≤ (rightBlock w p).card
      · refine Finset.mem_image.2 ⟨symmDiff Z {p}, ?_, (psi_psiFold w Z p).symm⟩
        exact Finset.mem_powerset.2 (symmDiff_le_sup.trans (Finset.union_subset
          (Finset.mem_powerset.1 hZ) (Finset.singleton_subset_iff.2 (by simpa using hp))))
      · rw [(isRelabelling_psiFold w Z).psi_eq_self (p := p) (by omega)]
        exact Finset.mem_image.2 ⟨Z, hZ, rfl⟩
  · obtain ⟨Z, -, rfl⟩ := Finset.mem_image.1 hv
    exact psiFold_mem_mClass w Z

/-- `ψ_T w` does not change the letter at position `i` if `w i` lies in no block `R_y(w)`,
`y ∈ T`. -/
theorem psiFold_apply_of_forall_notMem (w : Equiv.Perm (Fin n)) {i : Fin n} {T : Finset (Fin n)}
    (h : ∀ y ∈ T, w i ∉ rightBlock w y) : psiFold w T i = w i := by
  induction T using Finset.induction_on with
  | empty => rfl
  | insert p T hpT ih =>
    rw [psiFold_insert w hpT, (isRelabelling_psiFold w T).psi_apply_of_notMem
      (h p (Finset.mem_insert_self _ _)), ih fun y hy => h y (Finset.mem_insert_of_mem hy)]

/-- If `|R_i(w)| ≥ 2` and `|R_y(w)| ≤ |R_i(w)|` for `y ≠ i`, then `w i ∉ R_y(w)`. -/
theorem notMem_rightBlock_of_card_le (w : Equiv.Perm (Fin n)) {i y : Fin n} (hyi : y ≠ i)
    (hi : 2 ≤ (rightBlock w i).card) (hy : (rightBlock w y).card ≤ (rightBlock w i).card) :
    w i ∉ rightBlock w y := by
  intro hmem
  rcases rightBlock_laminar w (Ne.symm hyi) with h | h | h
  · exact h _ (self_mem_rightBlock w i) hmem
  · exact (h _ hmem).2 rfl
  · have h1 : (rightBlock w i).card ≤ ((rightBlock w y).erase (w y)).card :=
      Finset.card_le_card fun v hv => Finset.mem_erase.2 ⟨(h v hv).2, (h v hv).1⟩
    rw [Finset.card_erase_of_mem (self_mem_rightBlock w y)] at h1
    omega

/-- `Z ↦ ψ_Z w` is injective on sets of positions `p` with `|R_p(w)| ≥ 2`. -/
theorem psiFold_injOn (w : Equiv.Perm (Fin n)) :
    Set.InjOn (psiFold w) ↑(univ.filter fun p => 2 ≤ (rightBlock w p).card).powerset := by
  intro Z hZ Z' hZ' hZZ
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    at hZ hZ'
  have hY : psiFold w (symmDiff Z' Z) = w := by
    rw [← psiFold_psiFold, ← hZZ, psiFold_psiFold, symmDiff_self, Finset.bot_eq_empty,
      psiFold_empty]
  by_contra hne
  obtain ⟨i, hiY, hmax⟩ := Finset.exists_max_image (symmDiff Z' Z)
    (fun p => (rightBlock w p).card)
    (Finset.nonempty_iff_ne_empty.2 fun h => hne (symmDiff_eq_bot.1 h).symm)
  have hYI : symmDiff Z' Z ⊆ _ := symmDiff_le_sup.trans (Finset.union_subset hZ' hZ)
  have hiI : 2 ≤ (rightBlock w i).card := by simpa using hYI hiY
  have key := (isRelabelling_psiFold w ((symmDiff Z' Z).erase i)).psi_apply_self_ne hiI
  rw [← psiFold_insert w (Finset.notMem_erase i _), Finset.insert_erase hiY, hY,
    psiFold_apply_of_forall_notMem w fun y hy => notMem_rightBlock_of_card_le w
      (Finset.ne_of_mem_erase hy) hiI (hmax y (Finset.mem_of_mem_erase hy))] at key
  exact key rfl

/-- Fact 1: the class `[w]` has `2 ^ ι(w)` elements. -/
@[enumerative_combinatorics "lem_1_6_p58_fact1"]
theorem card_mClass (w : Equiv.Perm (Fin n)) :
    (mClass w).card = 2 ^ numInternal (minMaxTree (permWord w)) := by
  rw [mClass_eq_image_psiFold, Finset.card_image_of_injOn (psiFold_injOn w), Finset.card_powerset,
    numInternal_minMaxTree_eq]

/-! ### The positions of a block -/

/-- In a list `U ++ M ++ W` without duplicates, the entry at position `q` lies in `M` if and
only if `|U| ≤ q < |U| + |M|`. -/
theorem getElem_mem_mid_iff {U M W : List ℕ} (hnd : (U ++ (M ++ W)).Nodup) {q : ℕ}
    (hq : q < (U ++ (M ++ W)).length) :
    (U ++ (M ++ W))[q] ∈ M ↔ U.length ≤ q ∧ q < U.length + M.length := by
  have h1 := List.nodup_append.1 hnd
  have h2 := List.nodup_append.1 h1.2.1
  constructor
  · intro hmem
    by_contra hc
    by_cases hqU : q < U.length
    · rw [List.getElem_append_left hqU] at hmem
      exact h1.2.2 _ (List.getElem_mem _) _ (List.mem_append_left _ hmem) rfl
    · have hqM : U.length + M.length ≤ q := by omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hmem
      exact h2.2.2 _ hmem _ (List.getElem_mem _) rfl
  · rintro ⟨h1', h2'⟩
    rw [List.getElem_append_right h1', List.getElem_append_left (by omega)]
    exact List.getElem_mem _

/-- If `permWord w = U ++ y :: V` and `q = |U|`, then `w q + 1 = y`. -/
theorem succ_eq_of_permWord_eq {w : Equiv.Perm (Fin n)} {q : Fin n} {U V : List ℕ} {y : ℕ}
    (h : permWord w = U ++ y :: V) (hq : q.val = U.length) : (w q).val + 1 = y := by
  rw [← getElem_permWord w q, List.getElem_of_eq h]
  simp [hq]

/-- For lists `P`, `Q` without duplicates, the root of the tree with left subtree `M(P)` and
right subtree `M(Q)` has a left child iff `P ≠ []` and a right child iff `Q ≠ []`. -/
theorem rootPattern_node_minMaxTree {x : ℕ} {P Q : List ℕ} (hP : P.Nodup) (hQ : Q.Nodup) :
    rootPattern (.node x (minMaxTree P) (minMaxTree Q)) =
      some (decide (P ≠ []), decide (0 < Q.length)) := by
  have h1 := minMaxTree_eq_nil_iff hP
  have h2 := minMaxTree_eq_nil_iff hQ
  simp only [rootPattern]
  cases hp : minMaxTree P <;> cases hq : minMaxTree Q <;> simp_all [List.length_pos_iff]

/-- A letter smaller or larger than the whole block `P ++ (w i + 1) :: Q` is smaller or larger
than every letter of `R_i(w)`. -/
theorem forall_rightBlock_lt_or_gt_of_subtreeAt {w : Equiv.Perm (Fin n)} {i q : Fin n}
    {P Q : List ℕ}
    (hs : subtreeAt ((w i).val + 1) (minMaxTree (permWord w)) =
      .node ((w i).val + 1) (minMaxTree P) (minMaxTree Q)) (hQ : Q.Nodup)
    (h : (∀ u ∈ P ++ ((w i).val + 1) :: Q, u < (w q).val + 1) ∨
      (∀ u ∈ P ++ ((w i).val + 1) :: Q, (w q).val + 1 < u)) :
    (∀ v ∈ rightBlock w i, v < w q) ∨ (∀ v ∈ rightBlock w i, w q < v) := by
  rcases h with h | h
  · refine Or.inl fun v hv => Fin.lt_def.2 ?_
    have := h _ (List.mem_append_right _ ((mem_rightBlock_iff_of_subtreeAt hs hQ).1 hv))
    omega
  · refine Or.inr fun v hv => Fin.lt_def.2 ?_
    have := h _ (List.mem_append_right _ ((mem_rightBlock_iff_of_subtreeAt hs hQ).1 hv))
    omega

/-- If `w i` has a left successor in `M(w)`, the letter before position `i` lies strictly between
two letters of `R_i(w)`. -/
theorem exists_rightBlock_lt_and_gt_of_left {w : Equiv.Perm (Fin n)} {i q : Fin n}
    {A P Q C : List ℕ} (hL : permWord w = A ++ P ++ ((w i).val + 1) :: Q ++ C)
    (hs : subtreeAt ((w i).val + 1) (minMaxTree (permWord w)) =
      .node ((w i).val + 1) (minMaxTree P) (minMaxTree Q)) (hQ : Q.Nodup)
    (hfirst : ∀ u ∈ P, ¬ IsExtremeIn (P ++ ((w i).val + 1) :: Q) u)
    (hpos : A.length + P.length = i.val) (hq : q.val + 1 = i.val) (hP : P ≠ []) :
    (∃ v ∈ rightBlock w i, v < w q) ∧ (∃ v ∈ rightBlock w i, w q < v) := by
  have hletter : ∀ u ∈ ((w i).val + 1) :: Q, ∃ v ∈ rightBlock w i, u = v.val + 1 := by
    intro u hu
    obtain ⟨v, rfl⟩ := exists_eq_succ_of_mem_permWord (w := w)
      (by rw [hL]; exact List.mem_append_left _ (List.mem_append_right _ hu))
    exact ⟨v, (mem_rightBlock_iff_of_subtreeAt hs hQ).2 hu, rfl⟩
  obtain ⟨P₀, p, rfl⟩ : ∃ P₀ p, P = P₀ ++ [p] :=
    ⟨P.dropLast, P.getLast hP, (List.dropLast_append_getLast hP).symm⟩
  have hqp : (w q).val + 1 = p := succ_eq_of_permWord_eq (U := A ++ P₀)
    (V := ((w i).val + 1) :: Q ++ C) (by rw [hL]; simp) (by simp at hpos ⊢; omega)
  have hne := hfirst ((w q).val + 1) (by rw [hqp]; simp)
  simp only [IsExtremeIn, not_or, not_forall, not_le] at hne
  obtain ⟨⟨y1, hy1, hy1'⟩, ⟨y2, hy2, hy2'⟩⟩ := hne
  obtain ⟨⟨m0, hm0, hmin⟩, M0, hM0, hmax⟩ :=
    exists_min_max_mem_of_forall_not_isExtremeIn (List.cons_ne_nil _ _) hfirst
  obtain ⟨v1, hv1, rfl⟩ := hletter m0 hm0
  obtain ⟨v2, hv2, rfl⟩ := hletter M0 hM0
  refine ⟨⟨v1, hv1, Fin.lt_def.2 ?_⟩, ⟨v2, hv2, Fin.lt_def.2 ?_⟩⟩
  · have := hmin y1 hy1
    omega
  · have := hmax y2 hy2
    omega

/-- If `w i` has no left successor in `M(w)`, the letter before position `i` is smaller or larger
than every letter of `R_i(w)`. -/
theorem forall_rightBlock_lt_or_gt_of_left {w : Equiv.Perm (Fin n)} {i q : Fin n}
    {A P Q C : List ℕ} (hL : permWord w = A ++ P ++ ((w i).val + 1) :: Q ++ C)
    (hs : subtreeAt ((w i).val + 1) (minMaxTree (permWord w)) =
      .node ((w i).val + 1) (minMaxTree P) (minMaxTree Q)) (hQ : Q.Nodup)
    (hA : ∀ a ∈ A.getLast?, (∀ u ∈ P ++ ((w i).val + 1) :: Q, u < a) ∨
      (∀ u ∈ P ++ ((w i).val + 1) :: Q, a < u))
    (hpos : A.length + P.length = i.val) (hq : q.val + 1 = i.val) (hP : P = []) :
    (∀ v ∈ rightBlock w i, v < w q) ∨ (∀ v ∈ rightBlock w i, w q < v) := by
  subst hP
  have hA' : A ≠ [] := by
    rintro rfl
    simp at hpos
    omega
  obtain ⟨A₀, a, rfl⟩ : ∃ A₀ a, A = A₀ ++ [a] :=
    ⟨A.dropLast, A.getLast hA', (List.dropLast_append_getLast hA').symm⟩
  have hqa : (w q).val + 1 = a := succ_eq_of_permWord_eq (U := A₀)
    (V := ((w i).val + 1) :: Q ++ C) (by rw [hL]; simp) (by simp at hpos ⊢; omega)
  apply forall_rightBlock_lt_or_gt_of_subtreeAt hs hQ
  rw [hqa]
  exact hA a (by simp)

/-- The letter after the positions of `R_i(w)` is smaller or larger than every letter of
`R_i(w)`. -/
theorem forall_rightBlock_lt_or_gt_of_right {w : Equiv.Perm (Fin n)} {i q : Fin n}
    {A P Q C : List ℕ} (hL : permWord w = A ++ P ++ ((w i).val + 1) :: Q ++ C)
    (hs : subtreeAt ((w i).val + 1) (minMaxTree (permWord w)) =
      .node ((w i).val + 1) (minMaxTree P) (minMaxTree Q)) (hQ : Q.Nodup)
    (hC : ∀ c ∈ C.head?, (∀ u ∈ P ++ ((w i).val + 1) :: Q, u < c) ∨
      (∀ u ∈ P ++ ((w i).val + 1) :: Q, c < u))
    (hpos : A.length + P.length = i.val) (hq : q.val = i.val + Q.length + 1) :
    (∀ v ∈ rightBlock w i, v < w q) ∨ (∀ v ∈ rightBlock w i, w q < v) := by
  have hC' : C ≠ [] := by
    rintro rfl
    have := congrArg List.length hL
    simp [permWord] at this
    omega
  obtain ⟨c, C₀, rfl⟩ := List.exists_cons_of_ne_nil hC'
  have hqc : (w q).val + 1 = c := succ_eq_of_permWord_eq
    (U := A ++ P ++ ((w i).val + 1) :: Q) (V := C₀) (by rw [hL]) (by simp; omega)
  apply forall_rightBlock_lt_or_gt_of_subtreeAt hs hQ
  rw [hqc]
  exact hC c (by simp)

/-- The data of Fact 2: the letters of `R_i(w)` occupy the positions `i, …, i + m`; the letter
before position `i` lies strictly between two letters of `R_i(w)` if `w i` has a left successor and
is smaller or larger than all of them otherwise; the letter after position `i + m` is smaller or
larger than all of them. -/
theorem exists_block_data (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ (m : ℕ) (b : Bool), i.val + m < n ∧
      (∀ q : Fin n, w q ∈ rightBlock w i ↔ i.val ≤ q.val ∧ q.val ≤ i.val + m) ∧
      childPattern ((w i).val + 1) (minMaxTree (permWord w)) = some (b, decide (0 < m)) ∧
      (b = true → 0 < i.val ∧ 0 < m) ∧
      (∀ q : Fin n, q.val + 1 = i.val → b = true →
        (∃ v ∈ rightBlock w i, v < w q) ∧ (∃ v ∈ rightBlock w i, w q < v)) ∧
      (∀ q : Fin n, q.val + 1 = i.val → b = false →
        (∀ v ∈ rightBlock w i, v < w q) ∨ (∀ v ∈ rightBlock w i, w q < v)) ∧
      (∀ q : Fin n, q.val = i.val + m + 1 →
        (∀ v ∈ rightBlock w i, v < w q) ∨ (∀ v ∈ rightBlock w i, w q < v)) := by
  obtain ⟨A, P, Q, C, hL, hs, hext, hfirst, hA, hC⟩ := exists_block_permWord w i
  set x := (w i).val + 1
  have hL' : permWord w = (A ++ P) ++ ((x :: Q) ++ C) := by rw [hL]; simp
  have hnd := permWord_nodup w
  rw [hL'] at hnd
  have hP : P.Nodup :=
    (hnd.sublist (List.sublist_append_left _ _)).sublist (List.sublist_append_right _ _)
  have hQ : Q.Nodup :=
    ((hnd.sublist (List.sublist_append_right _ _)).sublist (List.sublist_append_left _ _)).of_cons
  have hlen : A.length + P.length + (Q.length + 1 + C.length) = n := by
    have := congrArg List.length hL'
    simp [permWord] at this
    omega
  have hpos : A.length + P.length = i.val := by
    have h1 : (permWord w)[A.length + P.length]'(by simp [permWord]; omega) = x := by
      rw [List.getElem_of_eq hL']
      simp
    exact ((permWord_nodup w).getElem_inj_iff).1 (h1.trans (getElem_permWord w i).symm)
  refine ⟨Q.length, decide (P ≠ []), by omega, fun q => ?_, ?_, fun hb => ?_,
    fun q hq hb => exists_rightBlock_lt_and_gt_of_left hL hs hQ hfirst hpos hq (by simpa using hb),
    fun q hq hb => forall_rightBlock_lt_or_gt_of_left hL hs hQ hA hpos hq (by simpa using hb),
    fun q hq => forall_rightBlock_lt_or_gt_of_right hL hs hQ hC hpos hq⟩
  · have hq : q.val < ((A ++ P) ++ ((x :: Q) ++ C)).length := by simp; omega
    rw [mem_rightBlock_iff_of_subtreeAt hs hQ, ← getElem_permWord w q,
      show (permWord w)[q.val]'(by simp [permWord]) = ((A ++ P) ++ ((x :: Q) ++ C))[q.val]'hq
        from List.getElem_of_eq hL' _, getElem_mem_mid_iff hnd hq]
    simp only [List.length_append, List.length_cons]
    omega
  · rw [childPattern_eq_rootPattern, hs, rootPattern_node_minMaxTree hP hQ]
  · have hP' : P ≠ [] := by simpa using hb
    have h1 : 0 < P.length := List.length_pos_iff.2 hP'
    exact ⟨by omega, List.length_pos_iff.2 (ne_nil_of_ne_nil_of_isExtremeIn hP' hext hfirst)⟩

/-! ### Descents and `ψ_i` -/

/-- If two words compare equally at every pair of adjacent positions except at the descents
`T`, where they compare oppositely, their descent sets differ by `T`. -/
theorem descentSet_eq_symmDiff_of_pairs {α : Type*} [LinearOrder α] {v v' : Fin n → α}
    {T : Finset ℕ} (hT : ∀ t ∈ T, ∃ q q' : Fin n, q'.val = q.val + 1 ∧ t = q.val + 1)
    (h : ∀ q q' : Fin n, q'.val = q.val + 1 →
      (v' q' < v' q ↔ (v q' < v q ↔ q.val + 1 ∉ T))) :
    descentSet v' = symmDiff (descentSet v) T := by
  ext k
  rw [Finset.mem_symmDiff]
  by_cases hk : ∃ q q' : Fin n, q'.val = q.val + 1 ∧ k = q.val + 1
  · obtain ⟨q, q', hqq, rfl⟩ := hk
    rw [succ_mem_descentSet_iff v' hqq, succ_mem_descentSet_iff v hqq,
      h q q' hqq]
    tauto
  · have h1 : k ∉ descentSet v' := fun hm => hk (by
      obtain ⟨q, q', hqq, -, rfl⟩ := (mem_descentSet_iff v').1 hm
      exact ⟨q, q', hqq, rfl⟩)
    have h2 : k ∉ descentSet v := fun hm => hk (by
      obtain ⟨q, q', hqq, -, rfl⟩ := (mem_descentSet_iff v).1 hm
      exact ⟨q, q', hqq, rfl⟩)
    have h3 : k ∉ T := fun hm => hk (hT k hm)
    simp [h1, h2, h3]

/-- A letter `c` smaller or larger than all of `V` compares with `blockShift V x y`, `y ∈ V`,
as with `y`. -/
theorem blockShift_lt_iff_of_separated {V : Finset (Fin n)} {x y c : Fin n} (hy : y ∈ V)
    (h : (∀ v ∈ V, v < c) ∨ (∀ v ∈ V, c < v)) : blockShift V x y < c ↔ y < c := by
  rcases h with h | h
  · exact iff_of_true (h _ (blockShift_mem hy)) (h _ hy)
  · exact iff_of_false (not_lt.2 (h _ (blockShift_mem hy)).le) (not_lt.2 (h _ hy).le)

/-- If a letter `c` is smaller or larger than all of `V` and `y ∈ V`, then
`c` lies below `blockShift V x y` iff it lies below `y`. -/
theorem lt_blockShift_iff_of_separated {V : Finset (Fin n)} {x y c : Fin n} (hy : y ∈ V)
    (h : (∀ v ∈ V, v < c) ∨ (∀ v ∈ V, c < v)) : c < blockShift V x y ↔ c < y := by
  rcases h with h | h
  · exact iff_of_false (not_lt.2 (h _ (blockShift_mem hy)).le) (not_lt.2 (h _ hy).le)
  · exact iff_of_true (h _ (blockShift_mem hy)) (h _ hy)

/-- For an extreme letter `x` of `V` and a letter `c` strictly between two letters of `V`, the
shift `blockShift V x` reverses the comparison of `x` with `c`. -/
theorem blockShift_apply_self_lt_iff {V : Finset (Fin n)} {x c v₁ v₂ : Fin n} (hx : x ∈ V)
    (hext : IsExtremeFin V x) (hv₁ : v₁ ∈ V) (hv₁c : v₁ < c) (hv₂ : v₂ ∈ V) (hcv₂ : c < v₂) :
    blockShift V x x < c ↔ ¬ x < c := by
  by_cases hmin : ∀ v ∈ V, x ≤ v
  · exact iff_of_false
      (not_lt.2 (hcv₂.trans_le ((blockShift_apply_self hx hext).1 hmin v₂ hv₂)).le)
      (not_not.2 ((hmin v₁ hv₁).trans_lt hv₁c))
  · exact iff_of_true (((blockShift_apply_self hx hext).2 hmin v₁ hv₁).trans_lt hv₁c)
      (not_lt.2 (hcv₂.trans_le (hext.resolve_left hmin v₂ hv₂)).le)

/-- For an extreme letter `x` of `V` and `y ∈ V`, `y ≠ x`, the shift `blockShift V x` reverses
the comparison of `y` with `x`. -/
theorem blockShift_lt_blockShift_apply_self_iff {V : Finset (Fin n)} {x y : Fin n} (hx : x ∈ V)
    (hext : IsExtremeFin V x) (hy : y ∈ V) (hne : y ≠ x) :
    blockShift V x y < blockShift V x x ↔ ¬ y < x := by
  have hσne : blockShift V x y ≠ blockShift V x x := fun e => hne ((blockShift V x).injective e)
  by_cases hmin : ∀ v ∈ V, x ≤ v
  · exact iff_of_true
      (lt_of_le_of_ne ((blockShift_apply_self hx hext).1 hmin _ (blockShift_mem hy)) hσne)
      (not_lt.2 (hmin _ hy))
  · exact iff_of_false (not_lt.2 ((blockShift_apply_self hx hext).2 hmin _ (blockShift_mem hy)))
      (not_not.2 (lt_of_le_of_ne (hext.resolve_left hmin _ hy) hne))

/-- The effect of `κ_{i,w}` on the comparison of two adjacent letters, when `w i` has a right
successor: it is reversed exactly at the pair `(i, i + 1)` and, if `w i` also has a left successor,
at the pair `(i - 1, i)`. -/
theorem psiShift_lt_iff (w : Equiv.Perm (Fin n)) (i : Fin n) {b : Bool}
    (hc : childPattern ((w i).val + 1) (minMaxTree (permWord w)) = some (b, true))
    (q q' : Fin n) (hqq : q'.val = q.val + 1) :
    (psiShift w i (w q') < psiShift w i (w q) ↔
      (w q' < w q ↔ ¬ (q.val = i.val ∨ (b = true ∧ q'.val = i.val)))) := by
  obtain ⟨m, b', hin, hmem, hcp, -, hleftT, hleftF, hright⟩ := exists_block_data w i
  rw [hcp] at hc
  simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hc
  obtain ⟨rfl, hm⟩ := hc
  set V := rightBlock w i
  have hself : w i ∈ V := self_mem_rightBlock w i
  have hext : IsExtremeFin V (w i) := isExtremeFin_rightBlock w i
  have hwinj : ∀ a c : Fin n, w a = w c → a.val = c.val := fun a c h =>
    congrArg Fin.val (w.injective h)
  rw [psiShift_def]
  rcases lt_trichotomy (q.val + 1) i.val with h1 | h1 | h1
  · have hq : w q ∉ V := by rw [hmem]; omega
    have hq' : w q' ∉ V := by rw [hmem]; omega
    have hc : ¬ (q.val = i.val ∨ (b' = true ∧ q'.val = i.val)) := by
      rintro (h | ⟨-, h⟩) <;> omega
    rw [blockShift_apply_of_notMem hq, blockShift_apply_of_notMem hq']
    simp [hc]
  · have hq : w q ∉ V := by rw [hmem]; omega
    rw [show q' = i from Fin.ext (by omega), blockShift_apply_of_notMem hq]
    cases b' with
    | false =>
      have hqi' : q.val ≠ i.val := by omega
      simp only [hqi', Bool.false_eq_true, false_and, or_self, not_false_eq_true, iff_true]
      exact blockShift_lt_iff_of_separated hself (hleftF q h1 rfl)
    | true =>
      simp only [and_self, or_true, not_true_eq_false, iff_false]
      obtain ⟨⟨v1, hv1, hv1'⟩, ⟨v2, hv2, hv2'⟩⟩ := hleftT q h1 rfl
      exact blockShift_apply_self_lt_iff hself hext hv1 hv1' hv2 hv2'
  · rcases eq_or_lt_of_le (show i.val ≤ q.val by omega) with h2 | h2
    · rw [show q = i from Fin.ext h2.symm] at hqq ⊢
      simp only [true_or, not_true_eq_false, iff_false]
      exact blockShift_lt_blockShift_apply_self_iff hself hext (by rw [hmem]; omega)
        fun e => by have := hwinj _ _ e; omega
    · have hc : ¬ (q.val = i.val ∨ (b' = true ∧ q'.val = i.val)) := by
        rintro (h | ⟨-, h⟩) <;> omega
      simp only [hc, not_false_eq_true, iff_true]
      by_cases h3 : q.val + 1 ≤ i.val + m
      · have hq : w q ∈ V.erase (w i) := Finset.mem_erase.2
          ⟨fun e => by have := hwinj _ _ e; omega, by rw [hmem]; omega⟩
        have hq' : w q' ∈ V.erase (w i) := Finset.mem_erase.2
          ⟨fun e => by have := hwinj _ _ e; omega, by rw [hmem]; omega⟩
        exact (strictMonoOn_blockShift hself hext).lt_iff_lt (Finset.mem_coe.2 hq')
          (Finset.mem_coe.2 hq)
      · have hq' : w q' ∉ V := by rw [hmem]; omega
        rw [blockShift_apply_of_notMem hq']
        by_cases h4 : q.val ≤ i.val + m
        · exact lt_blockShift_iff_of_separated (by rw [hmem]; omega) (hright q' (by omega))
        · rw [blockShift_apply_of_notMem (show w q ∉ V by rw [hmem]; omega)]

/-- If `a_i` has two successors in `M(w)`, then exactly one of `i - 1`, `i` is a descent. -/
@[enumerative_combinatorics "lem_1_6_p58_two_children_descent"]
theorem xor_mem_descentSet (w : Equiv.Perm (Fin n)) (i : Fin n)
    (h : childPattern ((w i).val + 1) (minMaxTree (permWord w)) = some (true, true)) :
    (i.val ∈ descentSet ⇑w ↔ i.val + 1 ∉ descentSet ⇑w) := by
  obtain ⟨m, b, hin, hmem, hcp, hb1, hleftT, -, -⟩ := exists_block_data w i
  rw [hcp] at h
  simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
  obtain ⟨rfl, hm⟩ := h
  obtain ⟨hi0, -⟩ := hb1 rfl
  set V := rightBlock w i
  let q : Fin n := ⟨i.val - 1, by omega⟩
  let q1 : Fin n := ⟨i.val + 1, by omega⟩
  have e1 : i.val ∈ descentSet ⇑w ↔ w i < w q := by
    have := succ_mem_descentSet_iff (⇑w) (i := q) (j := i) (by simp [q]; omega)
    rwa [show q.val + 1 = i.val by simp [q]; omega] at this
  have e2 : i.val + 1 ∈ descentSet ⇑w ↔ w q1 < w i := succ_mem_descentSet_iff (⇑w) (j := q1) rfl
  rw [e1, e2]
  obtain ⟨⟨v1, hv1, hv1'⟩, ⟨v2, hv2, hv2'⟩⟩ := hleftT q (by simp [q]; omega) rfl
  have hq1V : w q1 ∈ V := by rw [hmem]; simp [q1]; omega
  have hne : w q1 ≠ w i := fun e => by
    have := congrArg Fin.val (w.injective e)
    simp [q1] at this
  rcases isExtremeFin_rightBlock w i with hmin | hmax
  · exact iff_of_true (lt_of_le_of_lt (hmin v1 hv1) hv1') (not_lt.2 (hmin _ hq1V))
  · exact iff_of_false (not_lt.2 (le_of_lt (lt_of_lt_of_le hv2' (hmax v2 hv2))))
      (not_not.2 (lt_of_le_of_ne (hmax _ hq1V) hne))

/-- Fact 2, first case: if `a_i` has only a right successor, `ψ_i` toggles the descent `i`. -/
@[enumerative_combinatorics "lem_1_6_p58_fact2"]
theorem descentSet_psi_of_right (w : Equiv.Perm (Fin n)) (i : Fin n)
    (h : childPattern ((w i).val + 1) (minMaxTree (permWord w)) = some (false, true)) :
    descentSet ⇑(psi w i) = symmDiff (descentSet ⇑w) {i.val + 1} := by
  have hpair := psiShift_lt_iff w i h
  obtain ⟨m, b, hin, -, hcp, -⟩ := exists_block_data w i
  rw [hcp] at h
  simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
  rw [psi_eq_psiShift_mul]
  apply descentSet_eq_symmDiff_of_pairs
  · intro t ht
    rw [Finset.mem_singleton] at ht
    exact ⟨i, ⟨i.val + 1, by omega⟩, rfl, ht⟩
  · intro q q' hqq
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hpair q q' hqq, Finset.mem_singleton]
    simp

/-- Fact 2, second case: if `a_i` has two successors, `ψ_i` toggles the descents `i - 1` and
`i`. -/
@[enumerative_combinatorics "lem_1_6_p58_fact2_two"]
theorem descentSet_psi_of_two (w : Equiv.Perm (Fin n)) (i : Fin n)
    (h : childPattern ((w i).val + 1) (minMaxTree (permWord w)) = some (true, true)) :
    descentSet ⇑(psi w i) = symmDiff (descentSet ⇑w) {i.val, i.val + 1} := by
  have hpair := psiShift_lt_iff w i h
  obtain ⟨m, b, hin, -, hcp, hb1, -⟩ := exists_block_data w i
  rw [hcp] at h
  simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
  obtain ⟨rfl, hm⟩ := h
  obtain ⟨hi0, -⟩ := hb1 rfl
  rw [psi_eq_psiShift_mul]
  apply descentSet_eq_symmDiff_of_pairs
  · intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨⟨i.val - 1, by omega⟩, i, by simp; omega, by simp; omega⟩
    · exact ⟨i, ⟨i.val + 1, by omega⟩, rfl, rfl⟩
  · intro q q' hqq
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hpair q q' hqq, Finset.mem_insert, Finset.mem_singleton]
    have : (q.val = i.val ∨ (true = true ∧ q'.val = i.val)) ↔
        (q.val + 1 = i.val ∨ q.val + 1 = i.val + 1) := by
      simp only [true_and]; omega
    rw [this]

/-- The `cd`-word `Φ_w = f₁ f₂ ⋯ fₙ`, with `f_i = c` if `a_i` has only a right successor in
`M(w)`, `f_i = d` if it has two successors, and `f_i = 1` if it is an endpoint. -/
@[enumerative_combinatorics "def_1_6_p59_cd_word"]
noncomputable def cdWord (w : Equiv.Perm (Fin n)) : FreeAlgebra ℤ CDLetter :=
  ((List.finRange n).map fun i =>
    match childPattern ((w i).val + 1) (minMaxTree (permWord w)) with
    | some (true, true) => FreeAlgebra.ι ℤ CDLetter.d
    | some (false, true) => FreeAlgebra.ι ℤ CDLetter.c
    | _ => 1).prod

end EnumerativeCombinatorics
