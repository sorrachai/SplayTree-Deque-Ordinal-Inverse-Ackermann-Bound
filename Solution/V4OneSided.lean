module

public import Challenge.V4Definitions
public import Solution.EmptyingMod1
public import Solution.FoldedLaws
public import Solution.BucketLeafB1

/-!
# `main_v4.tex` One-Sided Processes, Spine-Folding Bijection, and Previous-Rotation Lemma

Proves the Section 3, Appendix B, and Appendix D theorems on the literal `main_v4.tex`
`OneSidedProcess P` structure (Definition 3.1, with **no** baked-in `hKLBound`):

1. **Inductive invariants & upper-spine budget (`eq_3_K_budget`)**:
   - `oneSided_invariants` (BST, keys in `{1, ..., P}`, empty iff `b1 = none`,
     boundary on `leftSpine`, root has no right child),
   - `oneSided_validFoldedOps`,
   - `eq_3_K_budget` (`P = 0 → steps = []`, and `1 ≤ P → κ ≤ 2P - 2 < 2P`),
   - `toFoldedPopProcess` / `ofFoldedPopProcess` conversions and exact accessor/bucket
     bridge lemmas.
2. **Lemma B.1 (`lem_B_1_fold_steps`)**:
   - Two-sided tree bijection (`spineUnfold_spineFold`, `spineFold_spineUnfold`),
   - Exact per-`POP` rotation identity (`foldedPopPairs_spec`),
   - Bidirectional dynamic simulation (`fold_oneSidedPopExec`, `unfold_oneSidedProcess`).
3. **Lemma D.1 (`lem_D_1_prev_rotation`)**:
   - Verbatim previous-rotation lemma on `OneSidedProcess P`, including `(eR e).z ≤ e.z`.
4. **Bonus Section 3 helpers**:
   - `lem_3_7_rev_spine_general` (polymorphic reverse-spine initialization over any linear order),
   - `lem_3_8_push_shift_anchor` (`PUSH` and `SHIFT` preserve `foldedParent` of existing keys).
-/

set_option maxHeartbeats 1200000

public section

namespace Solution.V4OneSided

open SplayTree BinaryTree

/-! ## Private Spine-Folding / Unfolding Primitives -/

private lemma rootHasNoRightChild_spineFoldGo {α : Type} (prev : α) (acc : BinaryTree α)
    (frames : List (α × BinaryTree α)) :
    rootHasNoRightChild (spineFoldGo prev acc frames) := by
  induction frames generalizing prev acc with
  | nil => simp [spineFoldGo, rootHasNoRightChild]
  | cons p rest ih => exact ih p.1 (.node prev acc p.2)

private lemma rootHasNoRightChild_spineFoldTree {α : Type} (H : BinaryTree α) :
    rootHasNoRightChild (spineFoldTree H).1 := by
  cases H with
  | nil => simp [spineFoldTree, rootHasNoRightChild]
  | node b1 l1 r1 => exact rootHasNoRightChild_spineFoldGo b1 l1 (rightSpineFrames r1)

private lemma spineFoldTree_eq_nil_iff {α : Type} (H : BinaryTree α) :
    (spineFoldTree H).1 = .nil ↔ H = .nil := by
  cases H with
  | nil => simp [spineFoldTree]
  | node b1 l1 r1 =>
    simp [spineFoldTree, rightSpineFrames,
      Solution.EmptyingMod1.SpineFoldInternal.spineFoldGo_ne_nil]

private lemma spineFoldTree_invariants {P : ℕ} {H : BinaryTree ℕ}
    (hBST : H.IsBST) (hKeys : keyFinset H ⊆ Finset.Icc 1 P) :
    let st := spineFoldTree H
    st.1.IsBST ∧
    keyFinset st.1 ⊆ Finset.Icc 1 P ∧
    (st.1 = .nil ↔ st.2 = none) ∧
    (∀ b, st.2 = some b → b ∈ leftSpine st.1) ∧
    rootHasNoRightChild st.1 := by
  have h3a := Solution.EmptyingMod1.SpineFoldInternal.lem_3_5_part3a H hBST
  refine ⟨h3a.1, h3a.2.1 ▸ hKeys, ?_, ?_, rootHasNoRightChild_spineFoldTree H⟩
  · cases H with
    | nil => simp [spineFoldTree]
    | node b1 l1 r1 =>
      simp [spineFoldTree, rightSpineFrames,
        Solution.EmptyingMod1.SpineFoldInternal.spineFoldGo_ne_nil]
  · intro b hb
    cases H with
    | nil => simp [spineFoldTree] at hb
    | node b1 l1 r1 =>
      simp only [spineFoldTree, rightSpineFrames, Option.some.injEq] at hb
      subst hb
      simp [spineFoldTree, rightSpineFrames,
        Solution.EmptyingMod1.SpineFoldInternal.leftSpine_spineFoldGo]

private lemma spineFoldTree_spineUnfoldGo {α : Type} [DecidableEq α]
    (b1 pendingKey : α) (rightAcc t : BinaryTree α) (hb : b1 ∈ leftSpine t) :
    spineFoldTree (spineUnfoldGo b1 pendingKey rightAcc t) =
      (spineFoldGo pendingKey t (rightSpineFrames rightAcc), some b1) := by
  induction t generalizing pendingKey rightAcc with
  | nil => simp [leftSpine] at hb
  | node b l r ihl _ =>
    simp only [spineUnfoldGo]
    by_cases hbb : b = b1
    · subst hbb
      simp [spineFoldTree, rightSpineFrames, spineFoldGo]
    · simp only [hbb, ↓reduceIte]
      simp only [leftSpine, List.mem_append, List.mem_singleton] at hb
      have hbl : b1 ∈ leftSpine l := by
        rcases hb with h | h
        · exact h
        · exact absurd h.symm hbb
      rw [ihl b (.node pendingKey r rightAcc) hbl]
      simp [rightSpineFrames, spineFoldGo]

private lemma dropWhile_ne_append {α : Type} [DecidableEq α]
    (xs ys : List α) (b : α) (hnot : b ∉ xs) :
    (xs ++ b :: ys).dropWhile (fun x => decide (x ≠ b)) = b :: ys := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have ha : a ≠ b := fun h => hnot (by simp [h])
    have hrest : b ∉ rest := fun h => hnot (by simp [h])
    simp only [List.cons_append, List.dropWhile_cons,
      show decide (a ≠ b) = true from decide_eq_true ha, ↓reduceIte]
    exact ih hrest

private lemma upperSpine_spineFoldTree {H : BinaryTree ℕ} (hBST : H.IsBST) :
    upperSpine (spineFoldTree H).1 (spineFoldTree H).2 = rightSpine H := by
  cases H with
  | nil => rfl
  | node b1 l1 r1 =>
    have hb1not : b1 ∉ leftSpine l1 := fun h =>
      ne_of_lt (lt_of_IsBST_left l1 b1 r1 hBST
        (Solution.EmptyingMod1.SpineFoldInternal.mem_of_mem_leftSpine h)) rfl
    simp only [spineFoldTree, rightSpineFrames, upperSpine, rightSpine,
      Solution.EmptyingMod1.SpineFoldInternal.leftSpine_spineFoldGo,
      Solution.EmptyingMod1.SpineFoldInternal.map_fst_rightSpineFrames]
    exact dropWhile_ne_append (leftSpine l1) (rightSpine r1) b1 hb1not

private lemma findIdx_beq_eq_of_nodup {α : Type} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.findIdx (· == l[i]) = i := by
  have hlt : l.findIdx (· == l[i]) < l.length :=
    List.findIdx_lt_length_of_exists ⟨l[i], List.getElem_mem hi, beq_self_eq_true _⟩
  have heq : l[l.findIdx (· == l[i])] = l[i] :=
    eq_of_beq (List.findIdx_getElem (p := (· == l[i])) (w := hlt))
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

private lemma leftSpine_le_of_isRightRotEdge {T : BinaryTree ℕ} (hT : T.IsBST)
    {u v w : ℕ} (hv : v ∈ leftSpine T) (hedge : IsRightRotEdge T u v)
    (hw : w ∈ leftSpine T) (hwv : w < v) : w ≤ u := by
  induction T with
  | nil => simp [leftSpine] at hv
  | node k l r ihl _ =>
    rcases hedge with ⟨A, B, C, _, hsub⟩
    simp only [leftSpine, List.mem_append, List.mem_singleton] at hv hw
    rcases hv with hvl | rfl
    · have hvk : v < k := lt_of_IsBST_left l k r hT
        (Solution.EmptyingMod1.SpineFoldInternal.mem_of_mem_leftSpine hvl)
      simp only [subtreeAtKey, hvk, ↓reduceIte] at hsub
      have hwl : w ∈ leftSpine l := by
        rcases hw with h | rfl
        · exact h
        · omega
      exact ihl (IsBST_left_of_IsBST hT) hvl
        ⟨A, B, C, Solution.EmptyingMod1.SpineFoldInternal.mem_of_mem_leftSpine hvl, hsub⟩
        hwl
    · simp only [subtreeAtKey, lt_irrefl, ↓reduceIte] at hsub
      injection hsub with _ hl _
      subst hl
      have hwl : w ∈ leftSpine (.node u A B) := by
        rcases hw with h | rfl
        · exact h
        · omega
      simp only [leftSpine, List.mem_append, List.mem_singleton] at hwl
      rcases hwl with hwA | rfl
      · have hlu : (BinaryTree.node u A B).IsBST := IsBST_left_of_IsBST hT
        exact le_of_lt (lt_of_IsBST_left A u B hlu
          (Solution.EmptyingMod1.SpineFoldInternal.mem_of_mem_leftSpine hwA))
      · exact le_rfl

private lemma spineUnfoldOp_spineFoldSingleOp {P : ℕ} {H : BinaryTree ℕ} {op : OneSidedOp}
    (hBST : H.IsBST) (hValid : op.Valid P H) :
    spineUnfoldOp (spineFoldTree H)
      (Solution.EmptyingMod1.SpineFoldInternal.spineFoldSingleOp H op) = op := by
  cases op with
  | push w => rfl
  | pop s => rfl
  | rightSpineLeftRot d =>
    rcases hValid with ⟨hd1, hd2⟩
    by_cases hle : d ≤ 1
    · have hd : d = 1 := by omega
      subst hd
      simp [Solution.EmptyingMod1.SpineFoldInternal.spineFoldSingleOp, spineUnfoldOp]
    · obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
      have hm1 : m < (rightSpine H).length := by omega
      have hm2 : m + 1 < (rightSpine H).length := by omega
      simp only [Solution.EmptyingMod1.SpineFoldInternal.spineFoldSingleOp, hle, ↓reduceIte,
        Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega,
        List.getElem?_eq_getElem hm1, List.getElem?_eq_getElem hm2,
        spineUnfoldOp, upperSpine_spineFoldTree hBST]
      have hnd : (rightSpine H).Nodup :=
        (Solution.EmptyingMod1.SpineFoldInternal.pairwise_rightSpine hBST).imp ne_of_lt
      rw [findIdx_beq_eq_of_nodup hnd hm1]

private lemma spineUnfoldSingleOp_commute {P : ℕ} {H : BinaryTree ℕ} {op : FoldedOp}
    (hBST : H.IsBST) (hMin : op.ValidMinimal P (spineFoldTree H)) :
    let uop := spineUnfoldOp (spineFoldTree H) op
    uop.Valid P H ∧
    Solution.EmptyingMod1.SpineFoldInternal.spineFoldSingleOp H uop = op ∧
    op.Valid P (spineFoldTree H) ∧
    op.step (spineFoldTree H) = spineFoldTree (uop.step H) := by
  have hkl : (spineFoldTree H).1.toKeyList = H.toKeyList :=
    Solution.EmptyingMod1.SpineFoldInternal.toKeyList_spineFoldTree H
  have finish : ∀ uop : OneSidedOp,
      uop = spineUnfoldOp (spineFoldTree H) op →
      uop.Valid P H →
      Solution.EmptyingMod1.SpineFoldInternal.spineFoldSingleOp H uop = op →
      let u := spineUnfoldOp (spineFoldTree H) op
      u.Valid P H ∧
      Solution.EmptyingMod1.SpineFoldInternal.spineFoldSingleOp H u = op ∧
      op.Valid P (spineFoldTree H) ∧
      op.step (spineFoldTree H) = spineFoldTree (u.step H) := by
    intro uop heq hv hfold
    have hcomm := Solution.EmptyingMod1.SpineFoldInternal.spineFoldSingleOp_commute
      P 0 H uop hBST hv
    rw [hfold] at hcomm
    dsimp only
    rw [← heq]
    exact ⟨hv, hfold, hcomm.1, hcomm.2.1⟩
  cases op with
  | push w =>
    rcases hMin with ⟨hw1, hw2, hlt⟩
    apply finish (.push w) rfl _ rfl
    refine ⟨hw1, hw2, fun k hk => hlt k ?_⟩
    rw [mem_iff_mem_toKeyList, hkl, ← mem_iff_mem_toKeyList]
    exact hk
  | shift =>
    rcases hMin with ⟨b, hb, hroot_ne⟩
    cases H with
    | nil => simp [spineFoldTree] at hb
    | node b1 l1 r1 =>
      simp only [spineFoldTree, rightSpineFrames, Option.some.injEq] at hb
      subst hb
      cases r1 with
      | nil =>
        simp [spineFoldTree, rightSpineFrames, spineFoldGo, rootKey?] at hroot_ne
      | node b2 l2 r2 =>
        apply finish (.rightSpineLeftRot 1) rfl _ rfl
        simp [OneSidedOp.Valid, rightSpine]
  | upperRot u v =>
    rcases hMin with ⟨b, r, hb, hroot, hbu, huv, hvr, hu_ls, hv_ls, hedge⟩
    cases H with
    | nil => simp [spineFoldTree] at hb
    | node b1 l1 r1 =>
      have hst_bst : (spineFoldTree (.node b1 l1 r1)).1.IsBST :=
        (Solution.EmptyingMod1.SpineFoldInternal.lem_3_5_part3a _ hBST).1
      simp only [spineFoldTree, rightSpineFrames, Option.some.injEq] at hb
      subst hb
      have hls : leftSpine (spineFoldTree (.node b1 l1 r1)).1 =
          leftSpine l1 ++ rightSpine (.node b1 l1 r1) := by
        simp [spineFoldTree, rightSpineFrames, rightSpine,
          Solution.EmptyingMod1.SpineFoldInternal.leftSpine_spineFoldGo,
          Solution.EmptyingMod1.SpineFoldInternal.map_fst_rightSpineFrames]
      have hmem_rs : ∀ x, x ∈ leftSpine (spineFoldTree (.node b1 l1 r1)).1 → b1 ≤ x →
          x ∈ rightSpine (.node b1 l1 r1) := by
        intro x hx hbx
        rw [hls, List.mem_append] at hx
        rcases hx with hxl | hxr
        · have hlt := lt_of_IsBST_left l1 b1 r1 hBST
            (Solution.EmptyingMod1.SpineFoldInternal.mem_of_mem_leftSpine hxl)
          omega
        · exact hxr
      have hu_rs : u ∈ rightSpine (.node b1 l1 r1) := hmem_rs u hu_ls hbu
      have hv_rs : v ∈ rightSpine (.node b1 l1 r1) := hmem_rs v hv_ls (le_of_lt (lt_of_le_of_lt hbu huv))
      set rs := rightSpine (.node b1 l1 r1)
      have hpw : rs.Pairwise (· < ·) :=
        Solution.EmptyingMod1.SpineFoldInternal.pairwise_rightSpine hBST
      have hnd : rs.Nodup := hpw.imp ne_of_lt
      have hus : upperSpine (spineFoldTree (.node b1 l1 r1)).1
          (spineFoldTree (.node b1 l1 r1)).2 = rs := upperSpine_spineFoldTree hBST
      set m := rs.findIdx (· == u)
      have hm_lt : m < rs.length :=
        List.findIdx_lt_length_of_exists ⟨u, hu_rs, beq_self_eq_true u⟩
      have hrm : rs[m] = u := eq_of_beq (List.findIdx_getElem (p := (· == u)) (w := hm_lt))
      obtain ⟨j, hj_lt, hrj⟩ := List.getElem_of_mem hv_rs
      have hmj : m < j := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hjm
        · omega
        · have := List.pairwise_iff_getElem.mp hpw j m hj_lt hm_lt hjm
          omega
      have hj_eq : j = m + 1 := by
        by_contra hne
        have hm1_lt_j : m + 1 < j := by omega
        have hm1_lt : m + 1 < rs.length := by omega
        set w := rs[m + 1]
        have huw : u < w := hrm ▸ List.pairwise_iff_getElem.mp hpw m (m + 1) hm_lt hm1_lt (by omega)
        have hwv : w < v := hrj ▸ List.pairwise_iff_getElem.mp hpw (m + 1) j hm1_lt hj_lt hm1_lt_j
        have hw_ls : w ∈ leftSpine (spineFoldTree (.node b1 l1 r1)).1 := by
          rw [hls, List.mem_append]
          exact Or.inr (List.getElem_mem hm1_lt)
        have hle := leftSpine_le_of_isRightRotEdge hst_bst hv_ls hedge hw_ls hwv
        omega
      subst hj_eq
      have hroot_eq : r = rs.getLast (by simp [rs, rightSpine]) := by
        simp only [spineFoldTree, rightSpineFrames,
          Solution.EmptyingMod1.SpineFoldInternal.rootKey_spineFoldGo,
          Solution.EmptyingMod1.SpineFoldInternal.map_fst_rightSpineFrames,
          Option.some.injEq] at hroot
        exact hroot.symm
      have hm1_lt_last : m + 1 < rs.length - 1 := by
        by_contra hge
        have heq_last : m + 1 = rs.length - 1 := by omega
        have hveq : v = rs.getLast (by simp [rs, rightSpine]) := by
          rw [List.getLast_eq_getElem, ← hrj]
          exact congrArg (fun idx : Fin rs.length => rs[idx])
            (Fin.ext (a := ⟨m + 1, hj_lt⟩) (b := ⟨rs.length - 1, by omega⟩) heq_last)
        omega
      have huop_eq : spineUnfoldOp (spineFoldTree (.node b1 l1 r1)) (.upperRot u v) =
          .rightSpineLeftRot (m + 2) := by
        simp [spineUnfoldOp, hus, m]
      apply finish (.rightSpineLeftRot (m + 2)) huop_eq.symm
      · change 1 ≤ m + 2 ∧ m + 2 + 1 ≤ rs.length
        omega
      · have hnot : ¬ (m + 2 ≤ 1) := by omega
        simp only [Solution.EmptyingMod1.SpineFoldInternal.spineFoldSingleOp, hnot, ↓reduceIte,
          Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
        change (match rs[m]?, rs[m + 1]? with
          | some u', some v' => FoldedOp.upperRot u' v'
          | _, _ => FoldedOp.shift) = .upperRot u v
        rw [List.getElem?_eq_getElem hm_lt, List.getElem?_eq_getElem hj_lt, hrm, hrj]
  | pop s =>
    rcases hMin with ⟨hne, hmin⟩
    have hHne : H ≠ .nil := mt (spineFoldTree_eq_nil_iff H).mpr hne
    have hHmin : H.minKey? = some s := by
      rw [Solution.EmptyingMod1.SpineFoldInternal.minKey_eq_head_toKeyList, ← hkl,
        ← Solution.EmptyingMod1.SpineFoldInternal.minKey_eq_head_toKeyList]
      exact hmin
    exact finish (.pop s) rfl ⟨hHne, hHmin⟩ rfl

private lemma spineUnfoldOpList_sim {P : ℕ} (H : BinaryTree ℕ) (fops : List FoldedOp)
    (hBST : H.IsBST) (hKeys : keyFinset H ⊆ Finset.Icc 1 P)
    (hMin : ValidOneSidedProcessOps P (spineFoldTree H) fops) :
    let uops := spineUnfoldOpList (spineFoldTree H) fops
    ValidOneSidedOps P H uops ∧
    ValidFoldedOps P (spineFoldTree H) fops ∧
    spineFoldOpList H uops = fops ∧
    fops.foldl FoldedOp.step (spineFoldTree H) =
      spineFoldTree (uops.foldl OneSidedOp.step H) := by
  induction fops generalizing H with
  | nil => simp [spineUnfoldOpList, ValidOneSidedOps, ValidFoldedOps]
  | cons op rest ih =>
    obtain ⟨hmin1, hminRest⟩ := hMin
    obtain ⟨huv1, hfold1, hfv1, hstep1⟩ := spineUnfoldSingleOp_commute hBST hmin1
    obtain ⟨hBST1, hKeys1⟩ :=
      Solution.EmptyingMod1.SpineFoldInternal.oneSidedOp_preserves hBST hKeys huv1
    rw [hstep1] at hminRest
    obtain ⟨huRest, hfRest, hfoldRest, hsimRest⟩ :=
      ih ((spineUnfoldOp (spineFoldTree H) op).step H) hBST1 hKeys1 hminRest
    simp only [spineUnfoldOpList, hstep1]
    refine ⟨⟨huv1, huRest⟩, ⟨hfv1, hstep1 ▸ hfRest⟩, ?_, ?_⟩
    · rw [Solution.EmptyingMod1.SpineFoldInternal.spineFoldOpList_cons, hfold1, hfoldRest]
    · simp only [List.foldl_cons, hstep1, hsimRest]

private lemma spineUnfoldOpList_take (st : BinaryTree ℕ × Option ℕ) (fops : List FoldedOp)
    (τ : ℕ) :
    (spineUnfoldOpList st fops).take τ = spineUnfoldOpList st (fops.take τ) := by
  induction fops generalizing st τ with
  | nil => simp [spineUnfoldOpList]
  | cons op rest ih =>
    cases τ with
    | zero => rfl
    | succ τ' => simp [spineUnfoldOpList, ih]

private lemma validOneSidedProcessOps_take {P : ℕ} (st : BinaryTree ℕ × Option ℕ)
    (fops : List FoldedOp) (τ : ℕ) (h : ValidOneSidedProcessOps P st fops) :
    ValidOneSidedProcessOps P st (fops.take τ) := by
  induction fops generalizing st τ with
  | nil => simp [ValidOneSidedProcessOps]
  | cons op rest ih =>
    cases τ with
    | zero => trivial
    | succ τ' => exact ⟨h.1, ih (op.step st) τ' h.2⟩

private lemma spineUnfoldOpList_spineFoldOpList {P : ℕ} (H : BinaryTree ℕ)
    (uops : List OneSidedOp) (hBST : H.IsBST) (hKeys : keyFinset H ⊆ Finset.Icc 1 P)
    (hValid : ValidOneSidedOps P H uops) :
    spineUnfoldOpList (spineFoldTree H) (spineFoldOpList H uops) = uops := by
  induction uops generalizing H with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨hv1, hvRest⟩ := hValid
    obtain ⟨hBST1, hKeys1⟩ :=
      Solution.EmptyingMod1.SpineFoldInternal.oneSidedOp_preserves hBST hKeys hv1
    have hcomm := Solution.EmptyingMod1.SpineFoldInternal.spineFoldSingleOp_commute
      P 0 H op hBST hv1
    rw [Solution.EmptyingMod1.SpineFoldInternal.spineFoldOpList_cons, spineUnfoldOpList,
      spineUnfoldOp_spineFoldSingleOp hBST hv1, hcomm.2.1, ih (op.step H) hBST1 hKeys1 hvRest]

theorem validFoldedOps_to_minimal {P : ℕ} {st : BinaryTree ℕ × Option ℕ}
    {steps : List FoldedOp} (h : ValidFoldedOps P st steps) :
    ValidOneSidedProcessOps P st steps := by
  induction steps generalizing st with
  | nil => trivial
  | cons op rest ih =>
    refine ⟨?_, ih h.2⟩
    cases op with
    | push w => exact ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩
    | shift =>
      rcases h.1 with ⟨b, hb, _, hroot⟩
      exact ⟨b, hb, hroot⟩
    | upperRot u v =>
      rcases h.1 with ⟨b, r, hb, hr, _, hbu, huv, hvr, hu, hv, hedge⟩
      exact ⟨b, r, hb, hr, hbu, huv, hvr, hu, hv, hedge⟩
    | pop s =>
      rcases h.1 with ⟨_, hne, hmin, _, _⟩
      exact ⟨hne, hmin⟩

theorem filter_upper_eq_add_kappa (steps : List FoldedOp)
    (pAll pShift pRot : FoldedOp → Bool)
    (ha_sh : pAll .shift = true) (ha_ur : ∀ u v, pAll (.upperRot u v) = true)
    (ha_pu : ∀ w, pAll (.push w) = false) (ha_po : ∀ s, pAll (.pop s) = false)
    (hs_sh : pShift .shift = true) (hs_ur : ∀ u v, pShift (.upperRot u v) = false)
    (hs_pu : ∀ w, pShift (.push w) = false) (hs_po : ∀ s, pShift (.pop s) = false)
    (hr_sh : pRot .shift = false) (hr_ur : ∀ u v, pRot (.upperRot u v) = true)
    (hr_pu : ∀ w, pRot (.push w) = false) (hr_po : ∀ s, pRot (.pop s) = false) :
    (steps.filter pAll).length = (steps.filter pShift).length + (steps.filter pRot).length := by
  induction steps with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | push w => simp [ha_pu, hs_pu, hr_pu, ih]
    | shift => simp [ha_sh, hs_sh, hr_sh, ih]; omega
    | upperRot u v => simp [ha_ur, hs_ur, hr_ur, ih]; omega
    | pop s => simp [ha_po, hs_po, hr_po, ih]

private def unfoldExecOf {P : ℕ} (proc : OneSidedProcess P) : OneSidedPopExec P :=
  let hsim := spineUnfoldOpList_sim .nil proc.steps BinaryTree.IsBST.left
    (by simp [keyFinset]) proc.hValid
  { steps := spineUnfoldOpList (.nil, none) proc.steps
    hValid := hsim.1
    hEndEmpty := by
      have hsim_eq : proc.steps.foldl FoldedOp.step (.nil, none) =
          spineFoldTree ((spineUnfoldOpList (.nil, none) proc.steps).foldl
            OneSidedOp.step .nil) := hsim.2.2.2
      exact (spineFoldTree_eq_nil_iff _).mp (congrArg Prod.fst (hsim_eq.symm.trans proc.hEndEmpty))
    hPushCount := by
      have hfold : spineFoldOpList .nil (spineUnfoldOpList (.nil, none) proc.steps) =
          proc.steps := hsim.2.2.1
      refine Eq.trans (congrArg List.length ?_).symm proc.hPushCount
      conv_lhs => rw [← hfold]
      exact Solution.EmptyingMod1.SpineFoldInternal.filterMap_push_spineFoldOpList
        _ _ (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) rfl (fun _ _ => rfl)
        .nil (spineUnfoldOpList (.nil, none) proc.steps)
    hPopSeq := by
      have hfold : spineFoldOpList .nil (spineUnfoldOpList (.nil, none) proc.steps) =
          proc.steps := hsim.2.2.1
      have hp := proc.hPopSeq
      rw [← hfold] at hp
      rw [← hp]
      exact (Solution.EmptyingMod1.SpineFoldInternal.filterMap_pop_spineFoldOpList
        _ _ (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) rfl (fun _ _ => rfl)
        .nil (spineUnfoldOpList (.nil, none) proc.steps)).symm }

/-! ## 1. Inductive Invariants, `eq_3_K_budget`, and `FoldedPopProcess` Bridge -/

/-- Inductive invariants of any `OneSidedProcess P` at every timestamp `τ ≤ steps.length`
(Section 3, Definition 3.1). -/
theorem oneSided_invariants {P : ℕ} (proc : OneSidedProcess P) :
    ∀ τ : ℕ, τ ≤ proc.steps.length →
      (proc.treeAt τ).IsBST ∧
      keyFinset (proc.treeAt τ) ⊆ Finset.Icc 1 P ∧
      (proc.treeAt τ = .nil ↔ proc.b1At τ = none) ∧
      (∀ b, proc.b1At τ = some b → b ∈ leftSpine (proc.treeAt τ)) ∧
      rootHasNoRightChild (proc.treeAt τ) := by
  intro τ _
  have hsim := spineUnfoldOpList_sim .nil (proc.steps.take τ) BinaryTree.IsBST.left
    (by simp [keyFinset]) (validOneSidedProcessOps_take (.nil, none) proc.steps τ proc.hValid)
  dsimp only [spineFoldTree] at hsim
  obtain ⟨hBST, hKeys⟩ := Solution.EmptyingMod1.SpineFoldInternal.validOneSidedOps_preserves
    BinaryTree.IsBST.left (by simp [keyFinset]) hsim.1
  have hst : proc.stateAt τ =
      spineFoldTree ((spineUnfoldOpList (.nil, none) (proc.steps.take τ)).foldl
        OneSidedOp.step .nil) := hsim.2.2.2
  simpa [OneSidedProcess.treeAt, OneSidedProcess.b1At, hst] using
    spineFoldTree_invariants hBST hKeys

/-- Every `OneSidedProcess P` satisfies the strengthened `ValidFoldedOps` validity predicate. -/
theorem oneSided_validFoldedOps {P : ℕ} (proc : OneSidedProcess P) :
    ValidFoldedOps P (.nil, none) proc.steps :=
  (spineUnfoldOpList_sim .nil proc.steps BinaryTree.IsBST.left
    (by simp [keyFinset]) proc.hValid).2.1

/-- Inductive invariants and upper-spine step budget `κ ≤ 2P - 2 < 2P` (`eq:K-budget`),
proved directly from Definition 3.1 (`OneSidedProcess P`) without any baked-in `hKLBound`. -/
theorem eq_3_K_budget (P : ℕ) (proc : OneSidedProcess P) :
    (∀ τ : ℕ, τ ≤ proc.steps.length →
      (proc.treeAt τ).IsBST ∧
      keyFinset (proc.treeAt τ) ⊆ Finset.Icc 1 P ∧
      (proc.treeAt τ = .nil ↔ proc.b1At τ = none) ∧
      (∀ b, proc.b1At τ = some b → b ∈ leftSpine (proc.treeAt τ)) ∧
      rootHasNoRightChild (proc.treeAt τ)) ∧
    (P = 0 → proc.steps = []) ∧
    (1 ≤ P → proc.kappa ≤ 2 * P - 2 ∧ proc.kappa < 2 * P) := by
  refine ⟨oneSided_invariants proc, ?_, ?_⟩
  · intro hP0
    subst hP0
    cases hsteps : proc.steps with
    | nil => rfl
    | cons op rest =>
      have hv := proc.hValid
      rw [hsteps] at hv
      cases op with
      | push w =>
        have := hv.1
        simp [FoldedOp.ValidMinimal] at this
        omega
      | shift =>
        rcases hv.1 with ⟨b, hb, _⟩
        simp at hb
      | upperRot u v =>
        rcases hv.1 with ⟨b, r, hb, _⟩
        simp at hb
      | pop s =>
        exact absurd rfl hv.1.1
  · intro hP
    let exec := unfoldExecOf proc
    have hfold : spineFoldOpList .nil exec.steps = proc.steps :=
      (spineUnfoldOpList_sim .nil proc.steps BinaryTree.IsBST.left
        (by simp [keyFinset]) proc.hValid).2.2.1
    have hlen : proc.kappa = exec.kL := by
      unfold OneSidedProcess.kappa OneSidedProcess.kShift OneSidedProcess.kRot OneSidedPopExec.kL
      refine Eq.trans (filter_upper_eq_add_kappa proc.steps
        (fun | .shift => true | .upperRot _ _ => true | _ => false)
        _ _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).symm ?_
      rw [← hfold]
      exact Solution.EmptyingMod1.SpineFoldInternal.filter_upper_spineFoldOpList
        _ _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) .nil exec.steps
    have hkL := Solution.EmptyingMod1.SpineFoldInternal.exec_kL_le_two_mul_sub_two P hP exec
    omega

/-- Convert a literal `OneSidedProcess P` (no `hKLBound`) to a `FoldedPopProcess P`. -/
@[expose] def toFoldedPopProcess {P : ℕ} (proc : OneSidedProcess P) : FoldedPopProcess P where
  steps := proc.steps
  hValid := oneSided_validFoldedOps proc
  hEndEmpty := proc.hEndEmpty
  hPushCount := proc.hPushCount
  hPopSeq := proc.hPopSeq
  hKLBound := by
    by_cases hP : P = 0
    · exact Or.inl ⟨hP, (eq_3_K_budget P proc).2.1 hP⟩
    · have hP1 : 1 ≤ P := Nat.pos_of_ne_zero hP
      refine Or.inr ⟨hP1, ?_⟩
      have hlt : proc.kappa < 2 * P := ((eq_3_K_budget P proc).2.2 hP1).2
      refine lt_of_eq_of_lt ?_ hlt
      exact filter_upper_eq_add_kappa proc.steps _ _ _
        rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
        rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem toFoldedPopProcess_steps {P : ℕ} (proc : OneSidedProcess P) :
    (toFoldedPopProcess proc).steps = proc.steps := rfl

/-- Convert a `FoldedPopProcess P` to a literal `OneSidedProcess P` (dropping `hKLBound`). -/
@[expose] def ofFoldedPopProcess {P : ℕ} (proc : FoldedPopProcess P) : OneSidedProcess P where
  steps := proc.steps
  hValid := validFoldedOps_to_minimal proc.hValid
  hEndEmpty := proc.hEndEmpty
  hPushCount := proc.hPushCount
  hPopSeq := proc.hPopSeq

theorem ofFoldedPopProcess_steps {P : ℕ} (proc : FoldedPopProcess P) :
    (ofFoldedPopProcess proc).steps = proc.steps := rfl

/-! ### Accessor Bridge Lemmas -/

theorem toFolded_kShift {P : ℕ} (proc : OneSidedProcess P) :
    proc.kShift = (toFoldedPopProcess proc).kShift := rfl

theorem toFolded_kRot {P : ℕ} (proc : OneSidedProcess P) :
    proc.kRot = (toFoldedPopProcess proc).kRot := rfl

theorem toFolded_kappa {P : ℕ} (proc : OneSidedProcess P) :
    proc.kappa = (toFoldedPopProcess proc).kL := rfl

theorem toFolded_stateAt {P : ℕ} (proc : OneSidedProcess P) (τ : ℕ) :
    proc.stateAt τ = (toFoldedPopProcess proc).stateAt τ := rfl

theorem toFolded_treeAt {P : ℕ} (proc : OneSidedProcess P) (τ : ℕ) :
    proc.treeAt τ = (toFoldedPopProcess proc).treeAt τ := rfl

theorem toFolded_b1At {P : ℕ} (proc : OneSidedProcess P) (τ : ℕ) :
    proc.b1At τ = (toFoldedPopProcess proc).b1At τ := rfl

theorem toFolded_popStepIdx {P : ℕ} (proc : OneSidedProcess P) (s : ℕ) :
    proc.popStepIdx s = (toFoldedPopProcess proc).popStepIdx s := rfl

theorem toFolded_insStep {P : ℕ} (proc : OneSidedProcess P) (u : ℕ) :
    proc.insStep u = (toFoldedPopProcess proc).insStep u := rfl

theorem toFolded_rInt {P : ℕ} (proc : OneSidedProcess P) :
    proc.rInt = (toFoldedPopProcess proc).rInt := rfl

theorem toFolded_J {P : ℕ} (proc : OneSidedProcess P) :
    proc.J = (toFoldedPopProcess proc).J := rfl

theorem toFolded_nextCascadeRot? {P : ℕ} (proc : OneSidedProcess P) (e : InternalPopRot) :
    proc.nextCascadeRot? e = (toFoldedPopProcess proc).nextCascadeRot? e := rfl

theorem toFolded_mBase {P : ℕ} (proc : OneSidedProcess P) :
    proc.mBase = (toFoldedPopProcess proc).mBase := by
  ext e
  simp only [OneSidedProcess.mBase, FoldedPopProcess.mBase]
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [toFolded_rInt, toFoldedPopProcess_steps]

/-! ### Partition & Bucket Bridge Lemmas -/

private lemma sep_eq_top_iff_lo_le {M P : ℕ} {chain : Fin (M + 1) → List IntervalBlock}
    (hChain : IsNestedPartitionChain P chain) {s x : ℕ}
    (hs1 : 1 ≤ s) (hsx : s < x) (hxP : x ≤ P) :
    partSepScale P chain s x = M + 1 ↔ (blockAt (chain (Fin.last M)) x).lo ≤ s := by
  have hP := hChain.1
  have hbnd := Solution.BucketLeafB1.Core.partSepScale_bounds P chain hs1 (by omega)
    (by omega) hxP
  have hlt := Solution.BucketLeafB1.Core.lt_partSepScale_iff hChain hs1 (by omega)
    (by omega) hxP (Fin.last M)
  have hQx := Solution.BucketLeafB1.Core.blockAt_mem_and_bounds hP
    (hChain.2.2.1 (Fin.last M)) (by omega) hxP
  have hQs := Solution.BucketLeafB1.Core.blockAt_mem_and_bounds hP
    (hChain.2.2.1 (Fin.last M)) hs1 (by omega)
  constructor
  · intro heq
    have hbe : blockAt (chain (Fin.last M)) s = blockAt (chain (Fin.last M)) x :=
      hlt.mp (by simp [heq])
    rw [← hbe]
    exact hQs.2.1
  · intro hlo
    have hbe : blockAt (chain (Fin.last M)) s = blockAt (chain (Fin.last M)) x :=
      Solution.BucketLeafB1.Core.blockAt_eq_of_mem hP (hChain.2.2.1 (Fin.last M))
        hQx.1 ⟨hlo, by omega⟩
    have hm : M < partSepScale P chain s x := by simpa using hlt.mpr hbe
    omega

theorem toFolded_leafRotations {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (hChain : IsNestedPartitionChain P chain) :
    proc.leafRotations chain = leafRotations P (toFoldedPopProcess proc) chain := by
  have hP := hChain.1
  have hord := (Solution.FoldedLaws.lem_3_6_folded_laws P hP (toFoldedPopProcess proc)).2.1.2
  ext e
  simp only [OneSidedProcess.leafRotations, leafRotations, bLeafExit, bLeafAct,
    Finset.mem_union]
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [rotLeftScale, rotRightScale, toFolded_rInt]
  constructor
  · rintro ⟨he, hlam, hrho⟩
    obtain ⟨hs1, hsx, hxy, hyz, hzP, _⟩ := hord e he
    have hlo := (sep_eq_top_iff_lo_le hChain hs1 hsx (by omega)).mp hlam
    rcases lt_or_ge (blockAt (chain (Fin.last M)) e.x).hi e.z with hlt | hge
    · exact Or.inl ⟨he, hrho, hlo, hlt⟩
    · exact Or.inr ⟨he, hrho, hlo, hge⟩
  · rintro (⟨he, hrho, hlo, _⟩ | ⟨he, hrho, hlo, _⟩) <;>
    · obtain ⟨hs1, hsx, hxy, hyz, hzP, _⟩ := hord e he
      exact ⟨he, (sep_eq_top_iff_lo_le hChain hs1 hsx (by omega)).mpr hlo, hrho⟩

theorem toFolded_climbingRotations {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (hChain : IsNestedPartitionChain P chain) :
    proc.climbingRotations chain = climbingRotations P (toFoldedPopProcess proc) chain := by
  have hP := hChain.1
  have hord := (Solution.FoldedLaws.lem_3_6_folded_laws P hP (toFoldedPopProcess proc)).2.1.2
  ext e
  simp only [OneSidedProcess.climbingRotations, climbingRotations, b1, bLeafPre,
    Finset.mem_union]
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [rotLeftScale, rotRightScale, toFolded_rInt]
  constructor
  · rintro ⟨he, h1, hlt, hle⟩
    by_cases htop : partSepScale P chain e.x e.y = M + 1
    · right
      obtain ⟨hs1, hsx, hxy, hyz, hzP, _⟩ := hord e he
      have hnot : ¬ (blockAt (chain (Fin.last M)) e.x).lo ≤ e.s := fun hlo => by
        have := (sep_eq_top_iff_lo_le hChain hs1 hsx (by omega)).mpr hlo
        omega
      exact ⟨he, htop, by omega⟩
    · exact Or.inl ⟨he, h1, hlt, by omega⟩
  · rintro (⟨he, h1, hlt, hle⟩ | ⟨he, htop, hslt⟩)
    · exact ⟨he, h1, hlt, by omega⟩
    · obtain ⟨hs1, hsx, hxy, hyz, hzP, _⟩ := hord e he
      have hbnd := Solution.BucketLeafB1.Core.partSepScale_bounds P chain (u := e.s) (v := e.x)
        hs1 (by omega) (by omega) (by omega)
      have hne : partSepScale P chain e.s e.x ≠ M + 1 := fun heq => by
        have := (sep_eq_top_iff_lo_le hChain hs1 hsx (by omega)).mp heq
        omega
      exact ⟨he, hbnd.1, by omega, by omega⟩

theorem toFolded_sameScaleRotations {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) :
    proc.sameScaleRotations chain = sameScaleRotations P (toFoldedPopProcess proc) chain := by
  ext e
  simp only [OneSidedProcess.sameScaleRotations, sameScaleRotations, b3]
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [rotLeftScale, rotRightScale, toFolded_rInt]

theorem toFolded_descendingRotations {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) :
    proc.descendingRotations chain = descendingRotations P (toFoldedPopProcess proc) chain := by
  ext e
  simp only [OneSidedProcess.descendingRotations, descendingRotations, b2]
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [rotLeftScale, rotRightScale, toFolded_rInt]

theorem toFolded_climbingTerminal {M P : ℕ} (T : ScaleTree) (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (hChain : IsNestedPartitionChain P chain) :
    proc.climbingTerminal T chain = climbingTerminal P T (toFoldedPopProcess proc) chain := by
  ext e
  simp only [OneSidedProcess.climbingTerminal, climbingTerminal, s1Set, Finset.mem_union]
  rw [Finset.mem_filter, Finset.mem_filter, toFolded_climbingRotations proc chain hChain]
  simp only [climbingRotations, Finset.mem_union, rotLeftScale, rotRightScale,
    toFolded_nextCascadeRot?]
  by_cases htop : partSepScale P chain e.x e.y = M + 1
  · have hnotb1 : e ∉ b1 P (toFoldedPopProcess proc) chain := by
      simp only [b1, Finset.mem_filter]
      intro h; omega
    simp [htop, hnotb1]
  · have hnotpre : e ∉ bLeafPre P (toFoldedPopProcess proc) chain := by
      simp only [bLeafPre, Finset.mem_filter]
      intro h; exact htop h.2.1
    simp only [hnotpre, or_false, htop, ↓reduceIte]
    exact Iff.rfl

theorem toFolded_climbingEntries {M P : ℕ} (T : ScaleTree) (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (hChain : IsNestedPartitionChain P chain) :
    proc.climbingEntries T chain = climbingEntries P T (toFoldedPopProcess proc) chain := by
  have hnonTerm :
      proc.climbingRotations chain \ proc.climbingTerminal T chain =
        b1 P (toFoldedPopProcess proc) chain \ s1Set P T (toFoldedPopProcess proc) chain := by
    rw [toFolded_climbingRotations proc chain hChain,
      toFolded_climbingTerminal T proc chain hChain]
    ext e
    simp only [climbingRotations, climbingTerminal, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hb1 | hpre, hnot⟩
      · exact ⟨hb1, fun hs => hnot (Or.inl hs)⟩
      · exact absurd (Or.inr hpre) hnot
    · rintro ⟨hb1, hnot⟩
      refine ⟨Or.inl hb1, ?_⟩
      rintro (hs | hpre)
      · exact hnot hs
      · simp only [b1, Finset.mem_filter] at hb1
        simp only [bLeafPre, Finset.mem_filter] at hpre
        omega
  ext e
  simp only [OneSidedProcess.climbingEntries, climbingEntries, eEnter]
  rw [Finset.mem_filter, Finset.mem_filter, hnonTerm,
    toFolded_climbingRotations proc chain hChain]
  exact Iff.rfl

theorem toFolded_descendingTerminal {M P : ℕ} (T : ScaleTree) (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) :
    proc.descendingTerminal T chain = s2Set P T (toFoldedPopProcess proc) chain := by
  ext e
  simp only [OneSidedProcess.descendingTerminal, s2Set]
  rw [Finset.mem_filter, Finset.mem_filter, toFolded_descendingRotations]
  exact Iff.rfl

theorem toFolded_sameScaleConfined {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) :
    proc.sameScaleConfined chain = b3Intra P (toFoldedPopProcess proc) chain := by
  ext e
  simp only [OneSidedProcess.sameScaleConfined, OneSidedProcess.sameScaleRotations, b3Intra]
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  dsimp only [rotLeftScale, rotRightScale]
  rw [toFolded_rInt]
  constructor
  · rintro ⟨⟨he, h1, heq, hle⟩, hcond⟩
    have h12 : 1 ≤ partSepScale P chain e.x e.y ∧ partSepScale P chain e.x e.y ≤ M := by omega
    simp only [hle, ↓reduceDIte] at hcond
    simp only [h12]
    exact ⟨he, heq, hcond⟩
  · rintro ⟨he, hcond⟩
    by_cases h12 : 1 ≤ partSepScale P chain e.x e.y ∧ partSepScale P chain e.x e.y ≤ M
    · simp only [h12] at hcond
      refine ⟨⟨he, hcond.1.symm ▸ h12.1, hcond.1, h12.2⟩, ?_⟩
      simp only [h12.2, ↓reduceDIte]
      exact hcond.2
    · simp only [h12, ↓reduceDIte] at hcond

theorem toFolded_sameScaleExiting {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) :
    proc.sameScaleExiting chain = b3Exit P (toFoldedPopProcess proc) chain := by
  ext e
  simp only [OneSidedProcess.sameScaleExiting, OneSidedProcess.sameScaleRotations, b3Exit]
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  dsimp only [rotLeftScale, rotRightScale]
  rw [toFolded_rInt]
  constructor
  · rintro ⟨⟨he, h1, heq, hle⟩, hcond⟩
    have h12 : 1 ≤ partSepScale P chain e.x e.y ∧ partSepScale P chain e.x e.y ≤ M := by omega
    simp only [hle, ↓reduceDIte] at hcond
    simp only [h12]
    exact ⟨he, heq, hcond⟩
  · rintro ⟨he, hcond⟩
    by_cases h12 : 1 ≤ partSepScale P chain e.x e.y ∧ partSepScale P chain e.x e.y ≤ M
    · simp only [h12] at hcond
      refine ⟨⟨he, hcond.1.symm ▸ h12.1, hcond.1, h12.2⟩, ?_⟩
      simp only [h12.2, ↓reduceDIte]
      exact hcond.2
    · simp only [h12, ↓reduceDIte] at hcond

theorem toFolded_sMax {P : ℕ} (proc : OneSidedProcess P) (Sp : IntervalBlock) :
    proc.sMax Sp = sMax (toFoldedPopProcess proc) Sp := rfl

theorem toFolded_tauEmpty {P : ℕ} (proc : OneSidedProcess P) (Sp : IntervalBlock) :
    proc.tauEmpty Sp = tauEmpty (toFoldedPopProcess proc) Sp := rfl

theorem toFolded_sameScaleCoreExit {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) :
    proc.sameScaleCoreExit chain = b3ExitAct P (toFoldedPopProcess proc) chain := by
  ext e
  simp only [OneSidedProcess.sameScaleCoreExit, b3ExitAct]
  rw [Finset.mem_filter, Finset.mem_filter, toFolded_sameScaleExiting]
  exact Iff.rfl

theorem toFolded_sameScaleLateExit {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) :
    proc.sameScaleLateExit chain = b3ExitPost P (toFoldedPopProcess proc) chain := by
  ext e
  simp only [OneSidedProcess.sameScaleLateExit, b3ExitPost]
  rw [Finset.mem_filter, Finset.mem_filter, toFolded_sameScaleExiting]
  exact Iff.rfl

theorem toFolded_phaseCoreExits {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p : ℕ) :
    proc.phaseCoreExits chain ℓ X p = vXp P (toFoldedPopProcess proc) chain ℓ X p := by
  unfold OneSidedProcess.phaseCoreExits vXp
  split_ifs with h
  · ext e
    simp only [toFolded_sameScaleCoreExit, rotRightScale, Finset.mem_filter]
  · rfl

theorem toFolded_leadBlocks {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p : ℕ) :
    proc.leadBlocks chain ℓ X p =
      promotedSubblockIndices P (toFoldedPopProcess proc) chain ℓ X p := by
  unfold OneSidedProcess.leadBlocks promotedSubblockIndices
  split_ifs with h
  · ext b
    simp only [toFolded_phaseCoreExits, Finset.mem_filter]
  · rfl

theorem toFolded_leadExits {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p : ℕ) :
    proc.leadExits chain ℓ X p = leadExitSet P (toFoldedPopProcess proc) chain ℓ X p := by
  unfold OneSidedProcess.leadExits leadExitSet
  split_ifs with h
  · simp only [toFolded_phaseCoreExits, toFolded_leadBlocks]
  · rfl

theorem toFolded_leadPopKey {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p c : ℕ) :
    proc.leadPopKey chain ℓ X p c = leadPopKey P (toFoldedPopProcess proc) chain ℓ X p c := by
  unfold OneSidedProcess.leadPopKey leadPopKey
  split_ifs with h
  · simp only [toFolded_leadExits]
  · rfl

theorem toFolded_cartesianExt {P : ℕ} (proc : OneSidedProcess P) (τ : ℕ) :
    proc.cartesianExt τ = cartesianExt (toFoldedPopProcess proc) τ := rfl

theorem toFolded_phaseBlockBST {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p τ : ℕ) :
    proc.phaseBlockBST chain ℓ X p τ =
      phaseBlockBST P (toFoldedPopProcess proc) chain ℓ X p τ := rfl

theorem toFolded_phaseSummaryBST {M P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p τ : ℕ) :
    proc.phaseSummaryBST chain ℓ X p τ =
      phaseSummaryBST P (toFoldedPopProcess proc) chain ℓ X p τ := rfl

/-! ## 2. Lemma B.1: Bidirectional Spine-Folding Bijection & Exact Per-`POP` Identity -/

/-- Forward tree-bijection direction (`spineUnfoldTree ∘ spineFoldTree = id` on BSTs). -/
theorem spineUnfold_spineFold (H : BinaryTree ℕ) (hBST : H.IsBST) :
    (spineFoldTree H).1.IsBST ∧
    keyFinset (spineFoldTree H).1 = keyFinset H ∧
    rootHasNoRightChild (spineFoldTree H).1 ∧
    ((spineFoldTree H).1 = .nil ↔ (spineFoldTree H).2 = none) ∧
    (∀ b, (spineFoldTree H).2 = some b → b ∈ leftSpine (spineFoldTree H).1) ∧
    spineUnfoldTree (spineFoldTree H).1 (spineFoldTree H).2 = H := by
  have h3a := Solution.EmptyingMod1.SpineFoldInternal.lem_3_5_part3a H hBST
  refine ⟨h3a.1, h3a.2.1, rootHasNoRightChild_spineFoldTree H, ?_, ?_, h3a.2.2⟩
  · cases H with
    | nil => simp [spineFoldTree]
    | node b1 l1 r1 =>
      simp [spineFoldTree, rightSpineFrames,
        Solution.EmptyingMod1.SpineFoldInternal.spineFoldGo_ne_nil]
  · intro b hb
    cases H with
    | nil => simp [spineFoldTree] at hb
    | node b1 l1 r1 =>
      simp only [spineFoldTree, rightSpineFrames, Option.some.injEq] at hb
      subst hb
      simp [spineFoldTree, rightSpineFrames,
        Solution.EmptyingMod1.SpineFoldInternal.leftSpine_spineFoldGo]

/-- Reverse tree-bijection direction (`spineFoldTree ∘ spineUnfoldTree = id` on folded states). -/
theorem spineFold_spineUnfold (t : BinaryTree ℕ) (b? : Option ℕ)
    (ht : t.IsBST) (hroot : rootHasNoRightChild t)
    (hemp : t = .nil ↔ b? = none)
    (hb : ∀ b, b? = some b → b ∈ leftSpine t) :
    (spineUnfoldTree t b?).IsBST ∧
    keyFinset (spineUnfoldTree t b?) = keyFinset t ∧
    spineFoldTree (spineUnfoldTree t b?) = (t, b?) := by
  have hinv : spineFoldTree (spineUnfoldTree t b?) = (t, b?) := by
    cases t with
    | nil =>
      have hnone : b? = none := hemp.mp rfl
      subst hnone; rfl
    | node bRoot lRoot rRoot =>
      have hr : rRoot = .nil := hroot
      subst hr
      cases b? with
      | none => exact absurd (hemp.mpr rfl) (by simp)
      | some b1 =>
        have hb1 := hb b1 rfl
        simp only [spineUnfoldTree]
        by_cases heq : bRoot = b1
        · subst heq
          simp [spineFoldTree, rightSpineFrames, spineFoldGo]
        · simp only [heq, ↓reduceIte]
          simp only [leftSpine, List.mem_append, List.mem_singleton] at hb1
          have hbl : b1 ∈ leftSpine lRoot := by
            rcases hb1 with h | h
            · exact h
            · exact absurd h.symm heq
          rw [spineFoldTree_spineUnfoldGo b1 bRoot .nil lRoot hbl]
          rfl
  have hkl : (spineUnfoldTree t b?).toKeyList = t.toKeyList := by
    rw [← Solution.EmptyingMod1.SpineFoldInternal.toKeyList_spineFoldTree, hinv]
  refine ⟨IsBST_of_toKeyList_eq hkl ht, ?_, hinv⟩
  rw [Solution.EmptyingMod1.SpineFoldInternal.keyFinset_eq_toKeyList_toFinset,
    Solution.EmptyingMod1.SpineFoldInternal.keyFinset_eq_toKeyList_toFinset t, hkl]

/-- Exact per-`POP` rotation identity comparing `foldedPopPairs (spineFoldTree H)` and
`popCascadePairs H` (Lemma B.1). -/
theorem foldedPopPairs_spec (H : BinaryTree ℕ) (hBST : H.IsBST) (hne : H ≠ .nil) :
    let ls := leftSpine H
    let k := ls.length - 1
    ((k = 0 ∨ k % 2 = 1) → foldedPopPairs (spineFoldTree H) = popCascadePairs H) ∧
    (2 ≤ k → k % 2 = 0 → ∃ u v : ℕ, ls[k - 1]? = some u ∧ ls[k]? = some v ∧
      popCascadePairs H = foldedPopPairs (spineFoldTree H) ++ [(u, v)]) ∧
    (popCascadePairs H).length =
      (foldedPopPairs (spineFoldTree H)).length + (if 2 ≤ k ∧ k % 2 = 0 then 1 else 0) := by
  cases H with
  | nil => exact absurd rfl hne
  | node b1 l1 r1 =>
    have hb1not : b1 ∉ leftSpine l1 := fun h =>
      ne_of_lt (lt_of_IsBST_left l1 b1 r1 hBST
        (Solution.EmptyingMod1.SpineFoldInternal.mem_of_mem_leftSpine h)) rfl
    have hsub : takeThrough (leftSpine (spineFoldTree (.node b1 l1 r1)).1) b1 =
        leftSpine (.node b1 l1 r1) := by
      simp only [spineFoldTree, rightSpineFrames, leftSpine,
        Solution.EmptyingMod1.SpineFoldInternal.leftSpine_spineFoldGo,
        Solution.EmptyingMod1.SpineFoldInternal.map_fst_rightSpineFrames]
      exact Solution.EmptyingMod1.SpineFoldInternal.takeThrough_append_of_not_mem _ _ _ hb1not
    set ls := leftSpine (.node b1 l1 r1)
    set k := ls.length - 1
    have hls_len : ls.length = k + 1 := by simp [ls, k, leftSpine]
    have htail_len : ls.tail.length = k := by simp [hls_len]
    have hfpp : foldedPopPairs (spineFoldTree (.node b1 l1 r1)) =
        (adjacentPairs ls.tail).take ((k - 1) / 2) := by
      change (adjacentPairs
        (takeThrough (leftSpine (spineFoldTree (.node b1 l1 r1)).1) b1).tail).take
          (((takeThrough (leftSpine (spineFoldTree (.node b1 l1 r1)).1) b1).length - 1 - 1) / 2) = _
      rw [hsub]
    have hadj_len : (adjacentPairs ls.tail).length = k / 2 := by
      rw [Solution.EmptyingMod1.SpineFoldInternal.length_adjacentPairs, htail_len]
    refine ⟨?_, ?_, ?_⟩
    · intro hpar
      rw [hfpp, popCascadePairs]
      apply List.take_of_length_le
      rw [hadj_len]
      omega
    · intro hk2 heven
      set h := (k - 1) / 2
      have hk_eq : k = 2 * h + 2 := by omega
      have hu_lt : k - 1 < ls.length := by omega
      have hv_lt : k < ls.length := by omega
      refine ⟨ls[k - 1], ls[k], List.getElem?_eq_getElem hu_lt, List.getElem?_eq_getElem hv_lt, ?_⟩
      set pre := ls.tail.take (2 * h)
      have hpre_len : pre.length = 2 * h := by
        rw [List.length_take]; omega
      have htail_eq : ls.tail = pre ++ [ls[k - 1], ls[k]] := by
        apply List.ext_getElem
        · simp [htail_len, hpre_len, hk_eq]
        · intro i hi1 hi2
          rw [List.getElem_tail]
          by_cases hip : i < 2 * h
          · rw [List.getElem_append_left (by omega)]
            simp [pre, List.getElem_take]
          · rw [List.getElem_append_right (by omega)]
            have hdiff : i - pre.length = 0 ∨ i - pre.length = 1 := by omega
            rcases hdiff with hd | hd
            · simp only [hd, List.getElem_cons_zero]
              congr 1; omega
            · simp only [hd, List.getElem_cons_succ, List.getElem_cons_zero]
              congr 1; omega
      have hpair_eq : adjacentPairs ls.tail = adjacentPairs pre ++ [(ls[k - 1], ls[k])] := by
        rw [htail_eq, Solution.EmptyingMod1.SpineFoldInternal.adjacentPairs_append_of_even
          pre _ (by omega)]
        rfl
      have hpre_adj_len : (adjacentPairs pre).length = h := by
        rw [Solution.EmptyingMod1.SpineFoldInternal.length_adjacentPairs, hpre_len]; omega
      rw [popCascadePairs, hfpp, hpair_eq, List.take_left' hpre_adj_len]
    · rw [popCascadePairs, hfpp, List.length_take, hadj_len]
      split_ifs <;> omega

/-- Forward dynamic folding: every `OneSidedPopExec P` folds to a `OneSidedProcess P`
with exact round-trip unfolding and `exec.cPop ≤ P + proc.J`. -/
theorem fold_oneSidedPopExec (P : ℕ) (hP : 1 ≤ P) (exec : OneSidedPopExec P) :
    ∃ proc : OneSidedProcess P,
      proc.steps = spineFoldOpList .nil exec.steps ∧
      (∀ τ ≤ exec.steps.length, proc.stateAt τ = spineFoldTree (exec.treeAt τ)) ∧
      spineUnfoldOpList (.nil, none) proc.steps = exec.steps ∧
      exec.cPop ≤ P + proc.J := by
  obtain ⟨_, fp, hsteps, hstate, hcost⟩ :=
    Solution.EmptyingMod1.SpineFoldInternal.lem_3_5_part3b P hP exec
  refine ⟨ofFoldedPopProcess fp, hsteps, hstate, ?_, hcost⟩
  rw [ofFoldedPopProcess_steps, hsteps]
  exact spineUnfoldOpList_spineFoldOpList .nil exec.steps BinaryTree.IsBST.left
    (by simp [keyFinset]) exec.hValid

/-- Converse dynamic unfolding: every `OneSidedProcess P` unfolds to a `OneSidedPopExec P`
with exact round-trip folding and `exec.cPop ≤ P + proc.J`. -/
theorem unfold_oneSidedProcess (P : ℕ) (hP : 1 ≤ P) (proc : OneSidedProcess P) :
    ∃ exec : OneSidedPopExec P,
      exec.steps = spineUnfoldOpList (.nil, none) proc.steps ∧
      (∀ τ ≤ proc.steps.length,
        exec.treeAt τ = spineUnfoldTree (proc.treeAt τ) (proc.b1At τ)) ∧
      spineFoldOpList .nil exec.steps = proc.steps ∧
      exec.cPop ≤ P + proc.J := by
  let exec := unfoldExecOf proc
  have hfold : spineFoldOpList .nil exec.steps = proc.steps :=
    (spineUnfoldOpList_sim .nil proc.steps BinaryTree.IsBST.left
      (by simp [keyFinset]) proc.hValid).2.2.1
  refine ⟨exec, rfl, ?_, hfold, ?_⟩
  · intro τ _
    have hsim := spineUnfoldOpList_sim .nil (proc.steps.take τ) BinaryTree.IsBST.left
      (by simp [keyFinset]) (validOneSidedProcessOps_take (.nil, none) proc.steps τ proc.hValid)
    obtain ⟨hBST, _⟩ := Solution.EmptyingMod1.SpineFoldInternal.validOneSidedOps_preserves
      BinaryTree.IsBST.left (by simp [keyFinset]) hsim.1
    have hst : proc.stateAt τ = spineFoldTree (exec.treeAt τ) := by
      change (proc.steps.take τ).foldl FoldedOp.step (.nil, none) =
        spineFoldTree (((spineUnfoldOpList (.nil, none) proc.steps).take τ).foldl
          OneSidedOp.step .nil)
      rw [spineUnfoldOpList_take]
      exact hsim.2.2.2
    have hBST' : (exec.treeAt τ).IsBST := by
      change (((spineUnfoldOpList (.nil, none) proc.steps).take τ).foldl
        OneSidedOp.step .nil).IsBST
      rw [spineUnfoldOpList_take]
      exact hBST
    rw [OneSidedProcess.treeAt, OneSidedProcess.b1At, hst]
    exact (spineUnfold_spineFold (exec.treeAt τ) hBST').2.2.2.2.2.symm
  · obtain ⟨proc', hsteps', _, _, hcost'⟩ := fold_oneSidedPopExec P hP exec
    have hJ : proc'.J = proc.J := by
      unfold OneSidedProcess.J OneSidedProcess.rInt
      rw [hsteps', hfold]
    omega

/-- **Lemma B.1 (`lem:fold-steps`)**: complete two-sided bijection between unfolded
`OneSidedPopExec P` and folded `OneSidedProcess P`, together with the exact tree bijection
and exact per-`POP` rotation identity. -/
theorem lem_B_1_fold_steps :
    ((∀ H : BinaryTree ℕ, H.IsBST →
        (spineFoldTree H).1.IsBST ∧
        keyFinset (spineFoldTree H).1 = keyFinset H ∧
        rootHasNoRightChild (spineFoldTree H).1 ∧
        ((spineFoldTree H).1 = .nil ↔ (spineFoldTree H).2 = none) ∧
        (∀ b, (spineFoldTree H).2 = some b → b ∈ leftSpine (spineFoldTree H).1) ∧
        spineUnfoldTree (spineFoldTree H).1 (spineFoldTree H).2 = H) ∧
     (∀ (t : BinaryTree ℕ) (b? : Option ℕ),
        t.IsBST → rootHasNoRightChild t → (t = .nil ↔ b? = none) →
        (∀ b, b? = some b → b ∈ leftSpine t) →
        (spineUnfoldTree t b?).IsBST ∧
        keyFinset (spineUnfoldTree t b?) = keyFinset t ∧
        spineFoldTree (spineUnfoldTree t b?) = (t, b?))) ∧
    (∀ H : BinaryTree ℕ, H.IsBST → H ≠ .nil →
      let ls := leftSpine H
      let k := ls.length - 1
      ((k = 0 ∨ k % 2 = 1) → foldedPopPairs (spineFoldTree H) = popCascadePairs H) ∧
      (2 ≤ k → k % 2 = 0 → ∃ u v : ℕ, ls[k - 1]? = some u ∧ ls[k]? = some v ∧
        popCascadePairs H = foldedPopPairs (spineFoldTree H) ++ [(u, v)]) ∧
      (popCascadePairs H).length =
        (foldedPopPairs (spineFoldTree H)).length + (if 2 ≤ k ∧ k % 2 = 0 then 1 else 0)) ∧
    (∀ (P : ℕ), 1 ≤ P → ∀ exec : OneSidedPopExec P,
      ∃ proc : OneSidedProcess P,
        proc.steps = spineFoldOpList .nil exec.steps ∧
        (∀ τ ≤ exec.steps.length, proc.stateAt τ = spineFoldTree (exec.treeAt τ)) ∧
        spineUnfoldOpList (.nil, none) proc.steps = exec.steps ∧
        exec.cPop ≤ P + proc.J) ∧
    (∀ (P : ℕ), 1 ≤ P → ∀ proc : OneSidedProcess P,
      ∃ exec : OneSidedPopExec P,
        exec.steps = spineUnfoldOpList (.nil, none) proc.steps ∧
        (∀ τ ≤ proc.steps.length,
          exec.treeAt τ = spineUnfoldTree (proc.treeAt τ) (proc.b1At τ)) ∧
        spineFoldOpList .nil exec.steps = proc.steps ∧
        exec.cPop ≤ P + proc.J) :=
  ⟨⟨spineUnfold_spineFold, spineFold_spineUnfold⟩,
   foldedPopPairs_spec,
   fold_oneSidedPopExec,
   unfold_oneSidedProcess⟩

/-! ## 3. Lemma D.1: Previous Rotation of the Same Key (`lem_D_1_prev_rotation`) -/

private lemma stateAt_succ_of_getElem? {P : ℕ} (fp : FoldedPopProcess P) {τ : ℕ}
    {op : FoldedOp} (_hτ : τ < fp.steps.length) (hop : fp.steps[τ]? = some op) :
    fp.stateAt (τ + 1) = op.step (fp.stateAt τ) := by
  unfold FoldedPopProcess.stateAt
  rw [List.take_add_one, hop, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private lemma mem_pop_step_of_ne_min {t : BinaryTree ℕ} {b? : Option ℕ} {s v : ℕ}
    (ht : t ≠ .nil) (hmin : t.minKey? = some s) (hv : v ∈ t) (hne : v ≠ s) :
    v ∈ ((FoldedOp.pop s).step (t, b?)).1 := by
  cases b? with
  | none => exact hv
  | some b =>
    obtain ⟨m, hm, hkl⟩ :=
      Solution.EmptyingMod1.SpineFoldInternal.toKeyList_spliceMin_of_ne_nil ht
    rw [hmin, Option.some.injEq] at hm
    subst hm
    have hv_sp : v ∈ spliceMin t := by
      rw [mem_iff_mem_toKeyList] at hv ⊢
      rw [hkl, List.mem_cons] at hv
      exact hv.resolve_left hne
    dsimp only [FoldedOp.step]
    by_cases hk0 : (takeThrough (leftSpine t) b).length - 1 = 0
    · simp only [hk0, ↓reduceIte]
      exact hv_sp
    · simp only [hk0, ↓reduceIte]
      rw [mem_iff_mem_toKeyList,
        Solution.EmptyingMod1.SpineFoldInternal.toKeyList_foldl_rotateRightEdge,
        ← mem_iff_mem_toKeyList]
      exact hv_sp

/-- **Lemma D.1 (`lem:prev-rotation`)**: fewer than `4P` basic pop rotations, and every
non-basic `e = (x, y, z)` has injective backward adjacent pair `e_L = (x, w_1, y)` and
`e_R = e_L⁺ = (y, w_2, z')` with `w_1 < y < w_2 < z' ≤ z`. -/
theorem lem_D_1_prev_rotation (P : ℕ) (hP : 1 ≤ P) (proc : OneSidedProcess P) :
    proc.mBase ⊆ proc.rInt ∧
    proc.mBase.card ≤ 2 * P + proc.kRot ∧
    2 * P + proc.kRot < 4 * P ∧
    ∃ eL eR : InternalPopRot → InternalPopRot,
      Set.InjOn eL (proc.rInt \ proc.mBase : Set InternalPopRot) ∧
      Set.InjOn eR (proc.rInt \ proc.mBase : Set InternalPopRot) ∧
      ∀ e ∈ proc.rInt \ proc.mBase,
        eL e ∈ proc.rInt ∧
        eR e ∈ proc.rInt ∧
        proc.nextCascadeRot? (eL e) = some (eR e) ∧
        (eL e).s = (eR e).s ∧
        (eL e).s < e.s ∧
        (∀ e' ∈ proc.rInt, e'.x = e.x → e'.s < e.s → e'.s ≤ (eL e).s) ∧
        (eL e).x = e.x ∧
        (eL e).z = e.y ∧
        (eR e).x = e.y ∧
        (eL e).s < e.x ∧ e.x < (eL e).y ∧ (eL e).y < e.y ∧
        e.y < (eR e).y ∧ (eR e).y < (eR e).z ∧ (eR e).z ≤ e.z := by
  let fp := toFoldedPopProcess proc
  have hlaw := Solution.FoldedLaws.lem_3_6_folded_laws P hP fp
  have hBST : ∀ τ ≤ fp.steps.length, (fp.treeAt τ).IsBST := fun τ hτ => (hlaw.1.1 τ hτ).1
  have hpopPar := hlaw.1.2.2.1
  have hmono := hlaw.1.2.2.2
  have hord := hlaw.2.1.2
  obtain ⟨hsub, hcard, h4P, eL, eR, hinjL, hinjR, hpt⟩ := hlaw.2.2
  rw [toFolded_mBase, toFolded_rInt, toFolded_kRot]
  refine ⟨hsub, hcard, h4P, eL, eR, hinjL, hinjR, ?_⟩
  intro e he
  obtain ⟨heL_r, heR_r, hnext, hs_eq, hs_lt, hmax, heLx, heLz, heRx,
    h1, h2, h3, h4, h5⟩ := hpt e he
  have he_r : e ∈ fp.rInt := (Finset.mem_sdiff.mp he).1
  have hpe := Solution.BucketLeafB1.Core.mem_rInt_props fp he_r
  have hpr := Solution.BucketLeafB1.Core.mem_rInt_props fp heR_r
  have hoe := hord e he_r
  have hor := hord (eR e) heR_r
  have hstep_lt : (eR e).stepIdx < e.stepIdx := by
    rw [hpr.2.2.2.1, hpe.2.2.2.1]
    exact Solution.BucketLeafB1.Core.popStepIdx_strictMono fp hpr.2.1 (by omega) hpe.2.2.1
  have hpar_after : foldedParent P (fp.treeAt ((eR e).stepIdx + 1)) e.y = (eR e).z := by
    have := (hpopPar (eR e).s hpr.2.1 hpr.2.2.1).1 (eR e) heR_r hpr.2.2.2.1
    simpa [← hpr.2.2.2.1, heRx] using this
  have hpar_before : foldedParent P (fp.treeAt e.stepIdx) e.y = e.z :=
    (Solution.BucketLeafB1.Core.rInt_foldedParent_before_pop fp hBST he_r
      (by omega) (by omega)).2
  have hy_in_r : e.y ∈ fp.treeAt (eR e).stepIdx := by
    rw [← heRx]
    exact Solution.EmptyingMod1.SpineFoldInternal.mem_of_mem_leftSpine
      (Solution.BucketLeafB1.Core.rInt_mem_leftSpine fp heR_r).1
  have hy_in_r1 : e.y ∈ fp.treeAt ((eR e).stepIdx + 1) := by
    have hval := Solution.BucketLeafB1.Core.valid_stepAt fp (eR e).stepIdx hpr.1
    have hget := hpr.2.2.2.2.1
    have hst1 := stateAt_succ_of_getElem? fp hpr.1 hget
    rw [List.getElem?_eq_getElem hpr.1, Option.some.injEq] at hget
    rw [hget] at hval
    obtain ⟨_, htne, htmin, _, _⟩ := hval
    change e.y ∈ (fp.stateAt ((eR e).stepIdx + 1)).1
    rw [hst1]
    exact mem_pop_step_of_ne_min htne htmin hy_in_r (by omega)
  have hy_in_e : e.y ∈ fp.treeAt e.stepIdx :=
    Solution.EmptyingMod1.SpineFoldInternal.mem_of_mem_leftSpine
      (Solution.BucketLeafB1.Core.rInt_mem_leftSpine fp he_r).2.1
  have hz_le : (eR e).z ≤ e.z := by
    rw [← hpar_after, ← hpar_before]
    exact (hmono ((eR e).stepIdx + 1) e.stepIdx e.y (by omega) (le_of_lt hpe.1)
      hy_in_r1 hy_in_e).1
  exact ⟨heL_r, heR_r, hnext, hs_eq, hs_lt, hmax, heLx, heLz, heRx,
    h1, h2, h3, h4, h5, hz_le⟩

/-! ## 4. Small Bonus Helpers (Lemma 3.7(1) Polymorphic & Lemma 3.8 `PUSH`/`SHIFT`) -/

private lemma validRevSpineOps_append {α : Type} [LinearOrder α] (t : BinaryTree α)
    (s1 s2 : List (RevSpineOp α)) :
    ValidRevSpineOps t (s1 ++ s2) ↔
      ValidRevSpineOps t s1 ∧ ValidRevSpineOps (s1.foldl RevSpineOp.step t) s2 := by
  induction s1 generalizing t with
  | nil => simp [ValidRevSpineOps]
  | cons op rest ih =>
    simp only [List.cons_append, ValidRevSpineOps, List.foldl_cons, ih, and_assoc]

private def buildRevSpineAux {α : Type} : ℕ → BinaryTree α → List (RevSpineOp α)
  | 0, _ => []
  | _ + 1, .nil => []
  | fuel + 1, .node u .nil B =>
    buildRevSpineAux fuel B ++ [.push u]
  | fuel + 1, .node u (.node a aL aR) B =>
    buildRevSpineAux fuel (.node a aL (.node u aR B)) ++ [.rotLeftRoot]

private lemma buildRevSpineAux_spec {α : Type} [LinearOrder α] :
    ∀ (fuel : ℕ) (H : BinaryTree α),
      2 * H.num_nodes - (rightSpine H).length ≤ fuel →
      H.IsBST →
      let initSteps := buildRevSpineAux fuel H
      ValidRevSpineOps .nil initSteps ∧
      initSteps.foldl RevSpineOp.step .nil = H ∧
      (initSteps.filter (fun | .push _ => true | _ => false)).length = H.num_nodes ∧
      (initSteps.filter (fun | .rotLeftRoot => true | _ => false)).length =
        H.num_nodes - (rightSpine H).length
  | 0, .nil, _, _ => by simp [buildRevSpineAux, ValidRevSpineOps, rightSpine]
  | 0, .node _ _ B, hfuel, _ => by
    have hrs := Solution.EmptyingMod1.SpineFoldInternal.rightSpine_length_le_num_nodes B
    simp only [num_nodes_node, rightSpine, List.length_cons] at hfuel
    omega
  | _ + 1, .nil, _, _ => by simp [buildRevSpineAux, ValidRevSpineOps, rightSpine]
  | fuel + 1, .node u .nil B, hfuel, hBST => by
    have hrsB := Solution.EmptyingMod1.SpineFoldInternal.rightSpine_length_le_num_nodes B
    have hfuelB : 2 * B.num_nodes - (rightSpine B).length ≤ fuel := by
      simp only [num_nodes_node, num_nodes_empty, rightSpine, List.length_cons] at hfuel
      omega
    obtain ⟨hvB, hfoldB, hpushB, hrotB⟩ :=
      buildRevSpineAux_spec fuel B hfuelB (IsBST_right_of_IsBST hBST)
    dsimp only [buildRevSpineAux]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [validRevSpineOps_append, hfoldB]
      exact ⟨hvB, fun k hk => gt_of_IsBST_right .nil u B hBST hk, trivial⟩
    · rw [List.foldl_append, hfoldB]; rfl
    · rw [List.filter_append]; simp [hpushB]; omega
    · rw [List.filter_append]; simp [hrotB, rightSpine]; omega
  | fuel + 1, .node u (.node a aL aR) B, hfuel, hBST => by
    let H' : BinaryTree α := .node a aL (.node u aR B)
    have hkl : H'.toKeyList = (BinaryTree.node u (.node a aL aR) B).toKeyList := by
      simp [H', toKeyList]
    have hBST' : H'.IsBST := IsBST_of_toKeyList_eq hkl hBST
    have hrsB := Solution.EmptyingMod1.SpineFoldInternal.rightSpine_length_le_num_nodes B
    have hfuel' : 2 * H'.num_nodes - (rightSpine H').length ≤ fuel := by
      simp only [H', num_nodes_node, rightSpine, List.length_cons] at hfuel ⊢
      omega
    obtain ⟨hv', hfold', hpush', hrot'⟩ := buildRevSpineAux_spec fuel H' hfuel' hBST'
    dsimp only [buildRevSpineAux]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [validRevSpineOps_append, hfold']
      exact ⟨hv', by simp [RevSpineOp.Valid, H', rightSpine], trivial⟩
    · rw [List.foldl_append, hfold']; rfl
    · rw [List.filter_append]; simp [hpush', H']; omega
    · rw [List.filter_append]
      simp only [H', num_nodes_node, rightSpine, List.length_cons] at hrot' ⊢
      simp [hrot']
      omega

/-- **Lemma 3.7(1) (general linear order)**: any BST `H_init` over an arbitrary `[LinearOrder α]`
is constructed from `.nil` by `|H_init|` minimum-key root insertions and
`|H_init| - |RS(H_init)|` root left rotations. -/
theorem lem_3_7_rev_spine_general {α : Type} [LinearOrder α] (H_init : BinaryTree α)
    (hBST : H_init.IsBST) :
    ∃ initSteps : List (RevSpineOp α),
      ValidRevSpineOps .nil initSteps ∧
      initSteps.foldl RevSpineOp.step .nil = H_init ∧
      (initSteps.filter (fun | .push _ => true | _ => false)).length = H_init.num_nodes ∧
      (initSteps.filter (fun | .rotLeftRoot => true | _ => false)).length =
        H_init.num_nodes - (rightSpine H_init).length :=
  ⟨buildRevSpineAux (2 * H_init.num_nodes) H_init,
   buildRevSpineAux_spec (2 * H_init.num_nodes) H_init (Nat.sub_le _ _) hBST⟩

/-- **Lemma 3.8 (`PUSH`/`SHIFT` anchor preservation)**: neither `PUSH(w)` nor `SHIFT` changes
the anchor `foldedParent P` of any key already present in the tree. -/
theorem lem_3_8_push_shift_anchor (P : ℕ) (_hP : 1 ≤ P) (proc : OneSidedProcess P) :
    (∀ τ w : ℕ, τ < proc.steps.length → proc.steps[τ]? = some (.push w) →
      ∀ v ∈ proc.treeAt τ,
        foldedParent P (proc.treeAt (τ + 1)) v = foldedParent P (proc.treeAt τ) v) ∧
    (∀ τ : ℕ, τ < proc.steps.length → proc.steps[τ]? = some .shift →
      ∀ v ∈ proc.treeAt τ,
        foldedParent P (proc.treeAt (τ + 1)) v = foldedParent P (proc.treeAt τ) v) := by
  let fp := toFoldedPopProcess proc
  refine ⟨?_, ?_⟩
  · intro τ w hτ hop v hv
    have hst1 := stateAt_succ_of_getElem? fp hτ hop
    have hval : (proc.steps[τ]'hτ).Valid P (fp.stateAt τ) :=
      Solution.BucketLeafB1.Core.valid_stepAt fp τ hτ
    rw [List.getElem?_eq_getElem hτ, Option.some.injEq] at hop
    rw [hop] at hval
    have hwv : w < v := hval.2.2.1 v hv
    change foldedParent P (fp.stateAt (τ + 1)).1 v = foldedParent P (fp.stateAt τ).1 v
    rw [hst1]
    rcases hst : fp.stateAt τ with ⟨t, _ | b⟩
    · have ht_nil : t = .nil := by
        have := hval.2.2.2.1
        rw [hst] at this
        exact this.mpr rfl
      subst ht_nil
      change v ∈ (fp.stateAt τ).1 at hv
      rw [hst] at hv
      cases hv
    · unfold foldedParent
      split_ifs with htop
      · rfl
      · exact Solution.BucketLeafB1.Core.foldedParentAux_modifyLeftAt_push t b w (P + 1) v hwv
  · intro τ hτ hop v _
    have hst1 := stateAt_succ_of_getElem? fp hτ hop
    change foldedParent P (fp.stateAt (τ + 1)).1 v = foldedParent P (fp.stateAt τ).1 v
    rw [hst1]
    rcases fp.stateAt τ with ⟨t, _ | b⟩ <;> rfl

end Solution.V4OneSided
