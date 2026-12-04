module

public import Challenge.V4Definitions
public import Solution.BSTProjections
public import Solution.TamariPreorder
public import Solution.BucketB3PostEscape
public import Solution.DirectProof

/-!
# `main_v4.tex` Section 4 & Appendix C Alignment (`Solution.V4Cascades`)

Implements the Section 4 and Appendix C alignment targets from `main_v4.tex` without modifying
any existing `Challenge/*.lean` or `Solution/*.lean` file:

1. **Lemma 4.3 (`lem_4_3_preorder_global_eq`)**: exact `D = 1` block-root summary BST
   `blockRootSummaryBST B blocks` (with exact equality `G(B') = G(B)` for all non-inter-block-root
   right rotations, including intra-block rotations, plus `normalizeBST` agreement).
2. **Proposition 4.2 (`prop_4_2_right_reach_general`)**: Tamari right-reach characterization
   `RightRotReachable t₁ t₂ ↔ RightReachLe t₁ t₂` for arbitrary finite BSTs on any `LinearOrder α`
   (including empty trees).
3. **Theorem 4.1 (`thm_4_1_mod2_cascade_sharp`, `thm_4_1_mod2_cascade_18`)**: sharp bounded-gap
   right-cascade bound `countCascadeBatches traj ≤ 6 * (Δ' + 3) * N` and `IsCascadeBoundConst 18`.
-/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

public section

namespace Solution.V4Cascades

open SplayTree
open BinaryTree

/-! ## Section 1: Exact `D = 1` Block-Root Summary BST (`lem_4_3_preorder_global_eq`) -/

private theorem consecutive_getElem_lt {blocks : List IntervalBlock}
    (hle : ∀ C ∈ blocks, C.lo ≤ C.hi) (hcons : ConsecutiveBlocks blocks)
    {i j : ℕ} (hij : i < j) (hj : j < blocks.length) :
    blocks[i].hi < blocks[j].lo := by
  induction blocks generalizing i j with
  | nil => simp at hj
  | cons C₁ rest ih =>
    cases rest with
    | nil => simp at hj; omega
    | cons C₂ tail =>
      rcases hcons with ⟨h12, hrest⟩
      have hle_rest : ∀ C ∈ C₂ :: tail, C.lo ≤ C.hi :=
        fun C hC => hle C (List.mem_cons_of_mem C₁ hC)
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => simp only [List.getElem_cons_zero, List.getElem_cons_succ]; omega
          | succ j'' =>
            have hC₂ : C₂.lo ≤ C₂.hi := hle C₂ (by simp)
            have hstep := ih hle_rest hrest (i := 0) (j := j'' + 1) (by omega)
              (by simp only [List.length_cons] at hj ⊢; omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hstep ⊢
            omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact ih hle_rest hrest (by omega) (by simp only [List.length_cons] at hj ⊢; omega)

private theorem consecutive_cover {blocks : List IntervalBlock} (hne : blocks ≠ [])
    (hle : ∀ C ∈ blocks, C.lo ≤ C.hi) (hcons : ConsecutiveBlocks blocks)
    {w : ℕ}
    (hlo : (blocks.head hne).lo ≤ w)
    (hhi : w ≤ (blocks.getLast hne).hi) :
    ∃ (i : ℕ) (hi : i < blocks.length), w ∈ blocks[i].toSet := by
  induction blocks with
  | nil => exact absurd rfl hne
  | cons C₁ rest ih =>
    cases rest with
    | nil =>
      refine ⟨0, by simp, ?_⟩
      simpa [IntervalBlock.toSet] using And.intro hlo hhi
    | cons C₂ tail =>
      rcases hcons with ⟨h12, hrest⟩
      by_cases hw : w ≤ C₁.hi
      · refine ⟨0, by simp, ?_⟩
        exact ⟨by simpa using hlo, hw⟩
      · have hne' : C₂ :: tail ≠ [] := List.cons_ne_nil _ _
        have hlo' : ((C₂ :: tail).head hne').lo ≤ w := by simp; omega
        have hhi' : w ≤ ((C₂ :: tail).getLast hne').hi := by
          simpa [List.getLast_cons hne'] using hhi
        obtain ⟨i, hi, hmem⟩ := ih hne' (fun C hC => hle C (List.mem_cons_of_mem C₁ hC))
          hrest hlo' hhi'
        exact ⟨i + 1, by simp at hi ⊢; omega, by simpa using hmem⟩

private theorem part_idx_unique {N : ℕ} {blocks : List IntervalBlock}
    (hPart : IsContiguousBlockPartition N blocks)
    {i j : ℕ} (hi : i < blocks.length) (hj : j < blocks.length)
    {w : ℕ} (hwi : w ∈ blocks[i].toSet) (hwj : w ∈ blocks[j].toSet) :
    i = j := by
  have hle : ∀ C ∈ blocks, C.lo ≤ C.hi := fun C hC => (hPart.1 C hC).2.1
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := consecutive_getElem_lt hle hPart.2.1 hlt hj
    change blocks[i].lo ≤ w ∧ w ≤ blocks[i].hi at hwi
    change blocks[j].lo ≤ w ∧ w ≤ blocks[j].hi at hwj
    omega
  · rfl
  · have := consecutive_getElem_lt hle hPart.2.1 hgt hi
    change blocks[i].lo ≤ w ∧ w ≤ blocks[i].hi at hwi
    change blocks[j].lo ≤ w ∧ w ≤ blocks[j].hi at hwj
    omega

private theorem subblockIndex1_of_getElem {N : ℕ} {blocks : List IntervalBlock}
    (hPart : IsContiguousBlockPartition N blocks)
    {i : ℕ} (hi : i < blocks.length) {w : ℕ} (hw : w ∈ blocks[i].toSet) :
    subblockIndex1 blocks w = i + 1 := by
  have hfind : blocks.findIdx? (fun S => decide (S.lo ≤ w ∧ w ≤ S.hi)) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hi, by simp [show blocks[i].lo ≤ w ∧ w ≤ blocks[i].hi from hw], ?_⟩
    intro j hj
    simp only [decide_eq_true_eq]
    intro hwj
    have := part_idx_unique hPart (lt_trans hj hi) hi hwj hw
    omega
  unfold subblockIndex1
  rw [hfind]

private theorem part_disjoint {N : ℕ} {blocks : List IntervalBlock}
    (hPart : IsContiguousBlockPartition N blocks)
    {C₁ C₂ : IntervalBlock} (hC₁ : C₁ ∈ blocks) (hC₂ : C₂ ∈ blocks)
    {w : ℕ} (hw₁ : w ∈ C₁.toSet) (hw₂ : w ∈ C₂.toSet) :
    C₁ = C₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC₂
  have hij := part_idx_unique hPart hi hj hw₁ hw₂
  subst hij
  rfl

private theorem part_cover {N : ℕ} (hN : 1 ≤ N) {blocks : List IntervalBlock}
    (hPart : IsContiguousBlockPartition N blocks)
    {w : ℕ} (hw : w ∈ Finset.Icc 1 N) :
    ∃ (i : ℕ) (hi : i < blocks.length), w ∈ blocks[i].toSet := by
  have hne : blocks ≠ [] := by
    intro hemp
    have hhl := hPart.2.2
    simp [hemp] at hhl
    omega
  have hhl := hPart.2.2
  rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne] at hhl
  rcases Finset.mem_Icc.mp hw with ⟨hw1, hwN⟩
  exact consecutive_cover hne (fun C hC => (hPart.1 C hC).2.1) hPart.2.1
    (by omega) (by omega)

private theorem part_rightRot_restrict {α : Type} [LinearOrder α]
    {t : BinaryTree α} {S : Set α} (ht : t.IsBST) (hLCA : IsLCAClosed t S)
    {u v : α} (huv : u < v) (hedge : IsRightRotEdge t u v)
    (hLCA' : IsLCAClosed (rotateRightEdge t u v) S) :
    (u ∈ S ∧ v ∈ S →
      IsRightRotEdge (restrictTree t S) u v ∧
      restrictTree (rotateRightEdge t u v) S = rotateRightEdge (restrictTree t S) u v) ∧
    (¬ (u ∈ S ∧ v ∈ S) →
      restrictTree (rotateRightEdge t u v) S = restrictTree t S) := by
  have hstep := (Solution.BSTProjections.lem_3_1_bst_projection t S ht hLCA).2.1
    u v (Or.inl ⟨huv, hedge⟩)
  dsimp only at hstep
  have hrot : rotateEdge t u v = rotateRightEdge t u v := by simp [rotateEdge, huv]
  rw [hrot] at hstep
  obtain ⟨hboth, hnot⟩ := hstep hLCA'
  refine ⟨fun hS => ?_, hnot⟩
  obtain ⟨hsingle, heq⟩ := hboth hS
  have hedgeS : IsRightRotEdge (restrictTree t S) u v := by
    rcases hsingle with ⟨_, hr⟩ | ⟨hvu, _⟩
    · exact hr
    · exact absurd hvu (not_lt_of_gt huv)
  have hrotS : rotateEdge (restrictTree t S) u v = rotateRightEdge (restrictTree t S) u v := by
    simp [rotateEdge, huv]
  rw [hrotS] at heq
  exact ⟨hedgeS, heq⟩

private theorem part_one_aux (N : ℕ) (hN : 1 ≤ N)
    (B : BinaryTree ℕ) (hB : B.IsBST) (hkB : keyFinset B = Finset.Icc 1 N)
    (blocks : List IntervalBlock) (hPart : IsContiguousBlockPartition N blocks) :
    IsLCAClosed B (preorderSummarySet B blocks 1 : Set ℕ) ∧
    (preorderSummaryBST B blocks 1).IsBST ∧
    (∀ w, w ∈ preorderSummaryBST B blocks 1 ↔ w ∈ preorderSummarySet B blocks 1) ∧
    (∀ a ∈ preorderSummaryBST B blocks 1, ∀ b ∈ preorderSummaryBST B blocks 1,
      a < b → subblockIndex1 blocks a < subblockIndex1 blocks b) ∧
    keyFinset (preorderSummaryBST B blocks 1) = preorderSummarySet B blocks 1 ∧
    (preorderSummarySet B blocks 1).card = blocks.length ∧
    (blockRootSummaryBST B blocks).IsBST ∧
    keyFinset (blockRootSummaryBST B blocks) = Finset.Icc 1 blocks.length := by
  have hcov : ∀ w ∈ B, ∃ C ∈ blocks, w ∈ C.toSet := by
    intro w hwB
    have hw_Icc : w ∈ Finset.Icc 1 N :=
      hkB ▸ (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset B w).mp hwB
    obtain ⟨i, hi, hwC⟩ := part_cover hN hPart hw_Icc
    exact ⟨blocks[i], List.getElem_mem hi, hwC⟩
  have hdisj : ∀ C₁ ∈ blocks, ∀ C₂ ∈ blocks, ∀ w, w ∈ C₁.toSet → w ∈ C₂.toSet → C₁ = C₂ :=
    fun _ h1 _ h2 _ hw1 hw2 => part_disjoint hPart h1 h2 hw1 hw2
  have hLCA : IsLCAClosed B (preorderSummarySet B blocks 1 : Set ℕ) :=
    Solution.BucketB3PostEscape.Internal57.isLCAClosed_preorderSummarySet_one hB hcov hdisj
  obtain ⟨hT_bst, hT_mem_raw⟩ :=
    (Solution.BSTProjections.lem_3_1_bst_projection B
      (preorderSummarySet B blocks 1 : Set ℕ) hB hLCA).1
  have hT_mem : ∀ w, w ∈ preorderSummaryBST B blocks 1 ↔ w ∈ preorderSummarySet B blocks 1 := by
    intro w
    rw [preorderSummaryBST, hT_mem_raw]
    refine ⟨fun h => h.2, fun hwS => ⟨?_, hwS⟩⟩
    obtain ⟨C, _, hfb⟩ :=
      (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB blocks w).mp hwS
    exact (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb).1
  have hmono : ∀ a ∈ preorderSummaryBST B blocks 1, ∀ b ∈ preorderSummaryBST B blocks 1,
      a < b → subblockIndex1 blocks a < subblockIndex1 blocks b := by
    intro a ha b hb hab
    obtain ⟨Ca, hCa, hfb_a⟩ :=
      (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB blocks a).mp
        ((hT_mem a).mp ha)
    obtain ⟨Cb, hCb, hfb_b⟩ :=
      (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB blocks b).mp
        ((hT_mem b).mp hb)
    obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp hCa
    obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hCb
    have ha_in := (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb_a).2
    have hb_in := (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb_b).2
    rw [subblockIndex1_of_getElem hPart hia ha_in, subblockIndex1_of_getElem hPart hib hb_in]
    rcases lt_trichotomy ia ib with hlt | rfl | hgt
    · omega
    · rw [hfb_a] at hfb_b; injection hfb_b with h; omega
    · have := consecutive_getElem_lt (fun C hC => (hPart.1 C hC).2.1) hPart.2.1 hgt hia
      change blocks[ia].lo ≤ a ∧ a ≤ blocks[ia].hi at ha_in
      change blocks[ib].lo ≤ b ∧ b ≤ blocks[ib].hi at hb_in
      omega
  have hkT : keyFinset (preorderSummaryBST B blocks 1) = preorderSummarySet B blocks 1 := by
    ext w
    rw [← Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset, hT_mem]
  have hG_bst : (blockRootSummaryBST B blocks).IsBST :=
    Solution.BucketB3PostEscape.Internal57.map_isBST_of_strictMonoOn hT_bst hmono
  have hkG : keyFinset (blockRootSummaryBST B blocks) = Finset.Icc 1 blocks.length := by
    ext c
    rw [blockRootSummaryBST,
      ← Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset,
      Solution.BucketB3PostEscape.Internal57.mem_map_iff]
    constructor
    · rintro ⟨w, hwT, rfl⟩
      obtain ⟨C, hC, hfb⟩ :=
        (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB blocks w).mp
          ((hT_mem w).mp hwT)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
      rw [subblockIndex1_of_getElem hPart hi
        (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb).2]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hc
      rcases Finset.mem_Icc.mp hc with ⟨hc1, hclen⟩
      have hi : c - 1 < blocks.length := by omega
      have hC_b := hPart.1 blocks[c - 1] (List.getElem_mem hi)
      have hlo_B : blocks[c - 1].lo ∈ B := by
        rw [Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset, hkB, Finset.mem_Icc]
        omega
      cases hfb : Solution.BucketB3PostEscape.Internal57.firstInBlock? B blocks[c - 1] with
      | none =>
        exact absurd (⟨le_rfl, hC_b.2.1⟩ : blocks[c - 1].lo ∈ blocks[c - 1].toSet)
          ((Solution.BucketB3PostEscape.Internal57.firstInBlock?_eq_none_iff hB blocks[c - 1]).mp
            hfb blocks[c - 1].lo hlo_B)
      | some w =>
        have hwC := (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb).2
        have hwT : w ∈ preorderSummaryBST B blocks 1 :=
          (hT_mem w).mpr
            ((Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB blocks w).mpr
              ⟨blocks[c - 1], List.getElem_mem hi, hfb⟩)
        refine ⟨w, hwT, ?_⟩
        rw [subblockIndex1_of_getElem hPart hi hwC]
        omega
  have hcard : (preorderSummarySet B blocks 1).card = blocks.length := by
    have himg : (preorderSummarySet B blocks 1).image (subblockIndex1 blocks) =
        Finset.Icc 1 blocks.length := by
      rw [← hkT, ← Solution.BucketB3PostEscape.Internal57.keyFinset_map, ← blockRootSummaryBST, hkG]
    have hinj : Set.InjOn (subblockIndex1 blocks) (preorderSummarySet B blocks 1 : Set ℕ) := by
      intro a ha b hb heq
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd heq (ne_of_lt (hmono a ((hT_mem a).mpr ha) b ((hT_mem b).mpr hb) hlt))
      · rfl
      · exact absurd heq (ne_of_gt (hmono b ((hT_mem b).mpr hb) a ((hT_mem a).mpr ha) hgt))
    rw [← Finset.card_image_of_injOn hinj, himg]
    simp
  exact ⟨hLCA, hT_bst, hT_mem, hmono, hkT, hcard, hG_bst, hkG⟩

/-- **Lemma 4.3** (`lem:preorder-global`, exact `D = 1` block-root summary BST):
For any BST `B` on `{1, ..., N}` (`N ≥ 1`) partitioned into contiguous blocks `blocks`,
the set of block roots `preorderSummarySet B blocks 1` is `LCA`-closed with one root per block,
the block-indexed summary tree `G(B) = blockRootSummaryBST B blocks` is a BST on
`{1, ..., blocks.length}`, and any right rotation `[u, v]` in `B` induces the right rotation
`[q_u, q_v]` on `G(B)` when `u, v` are roots of distinct blocks, and leaves `G(B)` literally
unchanged (`G(B') = G(B)`) in **all** other cases (including intra-block rotations). -/
theorem lem_4_3_preorder_global_eq (N : ℕ) (hN : 1 ≤ N)
    (B : BinaryTree ℕ) (hB : B.IsBST) (hkB : keyFinset B = Finset.Icc 1 N)
    (blocks : List IntervalBlock) (hPart : IsContiguousBlockPartition N blocks) :
    -- Part (1)
    (IsLCAClosed B (preorderSummarySet B blocks 1 : Set ℕ) ∧
     (preorderSummaryBST B blocks 1).IsBST ∧
     keyFinset (preorderSummaryBST B blocks 1) = preorderSummarySet B blocks 1 ∧
     (preorderSummarySet B blocks 1).card = blocks.length ∧
     (blockRootSummaryBST B blocks).IsBST ∧
     keyFinset (blockRootSummaryBST B blocks) = Finset.Icc 1 blocks.length) ∧
    -- Part (2): exact inter-block rotation and exact equality `G(B') = G(B)` in ALL other cases
    (∀ u v : ℕ, u < v → IsRightRotEdge B u v →
      let B' := rotateRightEdge B u v
      let qu := subblockIndex1 blocks u
      let qv := subblockIndex1 blocks v
      (qu ≠ qv ∧ u ∈ preorderSummarySet B blocks 1 ∧ v ∈ preorderSummarySet B blocks 1 →
        qu < qv ∧
        IsRightRotEdge (blockRootSummaryBST B blocks) qu qv ∧
        blockRootSummaryBST B' blocks = rotateRightEdge (blockRootSummaryBST B blocks) qu qv) ∧
      (¬ (qu ≠ qv ∧ u ∈ preorderSummarySet B blocks 1 ∧ v ∈ preorderSummarySet B blocks 1) →
        blockRootSummaryBST B' blocks = blockRootSummaryBST B blocks)) := by
  obtain ⟨hLCA, hT_bst, hT_mem, hmono, hkT, hcard, hG_bst, hkG⟩ :=
    part_one_aux N hN B hB hkB blocks hPart
  refine ⟨⟨hLCA, hT_bst, hkT, hcard, hG_bst, hkG⟩, ?_⟩
  intro u v huv hedge
  dsimp only
  set B' := rotateRightEdge B u v
  set f := subblockIndex1 blocks
  have hB' : B'.IsBST := Solution.BucketB3PostEscape.Internal57.rotateRightEdge_isBST hB u v
  have hkB' : keyFinset B' = Finset.Icc 1 N := by
    rw [Solution.BucketB3PostEscape.Internal57.keyFinset_rotateRightEdge, hkB]
  obtain ⟨hLCA', _, _, _, _, _, _, _⟩ := part_one_aux N hN B' hB' hkB' blocks hPart
  obtain ⟨hu_B, hv_B⟩ := Solution.BucketB3PostEscape.Internal57.mem_of_isRightRotEdge hedge
  have hu_Icc : u ∈ Finset.Icc 1 N :=
    hkB ▸ (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset B u).mp hu_B
  have hv_Icc : v ∈ Finset.Icc 1 N :=
    hkB ▸ (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset B v).mp hv_B
  obtain ⟨iu, hiu, hu_Cu⟩ := part_cover hN hPart hu_Icc
  obtain ⟨iv, hiv, hv_Cv⟩ := part_cover hN hPart hv_Icc
  have hqu : f u = iu + 1 := subblockIndex1_of_getElem hPart hiu hu_Cu
  have hqv : f v = iv + 1 := subblockIndex1_of_getElem hPart hiv hv_Cv
  by_cases hq : f u = f v
  · refine ⟨fun h => absurd hq h.1, fun _ => ?_⟩
    have hi_eq : iu = iv := by omega
    subst hi_eq
    set C₀ := blocks[iu]
    have hC₀_mem : C₀ ∈ blocks := List.getElem_mem hiu
    have hother : ∀ C ∈ blocks, C ≠ C₀ → ¬ (u ∈ C.toSet ∧ v ∈ C.toSet) := by
      intro C hC hne ⟨huC, _⟩
      exact hne (part_disjoint hPart hC hC₀_mem huC hu_Cu)
    by_cases hfb_v : Solution.BucketB3PostEscape.Internal57.firstInBlock? B C₀ = some v
    · rcases hedge with ⟨L, Q, R, hv_in, hsub⟩
      have hedge' : IsRightRotEdge B u v := ⟨L, Q, R, hv_in, hsub⟩
      set S : Set ℕ := (preorderSummarySet B blocks 1 : Set ℕ)
      set S' : Set ℕ := (preorderSummarySet B' blocks 1 : Set ℕ)
      have hvS : v ∈ S :=
        (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB blocks v).mpr
          ⟨C₀, hC₀_mem, hfb_v⟩
      have hfb'_u : Solution.BucketB3PostEscape.Internal57.firstInBlock? B' C₀ = some u := by
        rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge
              hB huv hedge' C₀).2 ⟨hu_Cu, hv_Cv⟩]
        simp [hfb_v]
      have huS' : u ∈ S' :=
        (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB' blocks u).mpr
          ⟨C₀, hC₀_mem, hfb'_u⟩
      have honly_B : ∀ w ∈ C₀.toSet, w ∈ S → w = v := by
        intro w hwC hwS
        obtain ⟨C, hC, hfb_w⟩ :=
          (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB blocks w).mp hwS
        have hCC₀ : C = C₀ := part_disjoint hPart hC hC₀_mem
          (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb_w).2 hwC
        subst hCC₀
        rw [hfb_v] at hfb_w; injection hfb_w with h; exact h.symm
      have honly_B' : ∀ w ∈ C₀.toSet, w ∈ S' → w = u := by
        intro w hwC hwS'
        obtain ⟨C, hC, hfb_w⟩ :=
          (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB' blocks w).mp
            hwS'
        have hCC₀ : C = C₀ := part_disjoint hPart hC hC₀_mem
          (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb_w).2 hwC
        subst hCC₀
        rw [hfb'_u] at hfb_w; injection hfb_w with h; exact h.symm
      have huS_not : u ∉ S := fun h => ne_of_lt huv (honly_B u hu_Cu h)
      have hvS'_not : v ∉ S' := fun h => ne_of_gt huv (honly_B' v hv_Cv h)
      have hiff : ∀ w, w ≠ u → w ≠ v → (w ∈ S' ↔ w ∈ S) := by
        intro w hwu hwv
        change w ∈ preorderSummarySet B' blocks 1 ↔ w ∈ preorderSummarySet B blocks 1
        rw [Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB',
          Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB]
        constructor
        · rintro ⟨C, hC, hfb'⟩
          by_cases hCC₀ : C = C₀
          · subst hCC₀; rw [hfb'_u] at hfb'; injection hfb' with h; exact absurd h.symm hwu
          · rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge
                  hB huv hedge' C).1 (hother C hC hCC₀)] at hfb'
            exact ⟨C, hC, hfb'⟩
        · rintro ⟨C, hC, hfb⟩
          by_cases hCC₀ : C = C₀
          · subst hCC₀; rw [hfb_v] at hfb; injection hfb with h; exact absurd h.symm hwv
          · refine ⟨C, hC, ?_⟩
            rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge
                  hB huv hedge' C).1 (hother C hC hCC₀)]
            exact hfb
      have hQ : ∀ q ∈ Q, q ∉ S := by
        intro q hq hqS
        have hsub_bst := Solution.BucketB3PostEscape.Internal57.subtreeAtKey_isBST hB v
        rw [hsub] at hsub_bst
        have hu_bst : (BinaryTree.node u L Q).IsBST := IsBST_left_of_IsBST hsub_bst
        have huq : u < q := gt_of_IsBST_right L u Q hu_bst hq
        have hqv_lt : q < v := lt_of_IsBST_left (.node u L Q) v R hsub_bst (.right hq)
        have hqC : q ∈ C₀.toSet :=
          ⟨le_trans hu_Cu.1 (le_of_lt huq), le_trans (le_of_lt hqv_lt) hv_Cv.2⟩
        exact ne_of_lt hqv_lt (honly_B q hqC hqS)
      exact Solution.BucketB3PostEscape.Internal57.restrictTree_rotateRightEdge_swap_map
        hB huv hv_in hsub hq hvS huS_not huS' hvS'_not hiff hQ
    · have hS_eq : (preorderSummarySet B' blocks 1 : Set ℕ) =
          (preorderSummarySet B blocks 1 : Set ℕ) := by
        ext w
        change w ∈ preorderSummarySet B' blocks 1 ↔ w ∈ preorderSummarySet B blocks 1
        rw [Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB',
          Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB]
        refine exists_congr (fun C => and_congr_right (fun hC => ?_))
        by_cases hCC₀ : C = C₀
        · subst hCC₀
          rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge
                hB huv hedge C₀).2 ⟨hu_Cu, hv_Cv⟩]
          simp [hfb_v]
        · rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge
                hB huv hedge C).1 (hother C hC hCC₀)]
      have hv_not : v ∉ (preorderSummarySet B blocks 1 : Set ℕ) := by
        intro hvS
        obtain ⟨C, hC, hfb⟩ :=
          (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB blocks v).mp hvS
        have hCC₀ : C = C₀ := part_disjoint hPart hC hC₀_mem
          (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb).2 hv_Cv
        subst hCC₀
        exact hfb_v hfb
      rw [hS_eq] at hLCA'
      have htree : preorderSummaryBST B' blocks 1 = preorderSummaryBST B blocks 1 := by
        unfold preorderSummaryBST
        rw [hS_eq]
        exact (part_rightRot_restrict hB hLCA huv hedge hLCA').2 (fun h => hv_not h.2)
      simp only [blockRootSummaryBST, htree]
  · have hnot_same : ∀ C ∈ blocks, ¬ (u ∈ C.toSet ∧ v ∈ C.toSet) := by
      rintro C hC ⟨huC, hvC⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
      exact hq ((subblockIndex1_of_getElem hPart hi huC).trans
        (subblockIndex1_of_getElem hPart hi hvC).symm)
    have hS_eq : (preorderSummarySet B' blocks 1 : Set ℕ) =
        (preorderSummarySet B blocks 1 : Set ℕ) := by
      ext w
      change w ∈ preorderSummarySet B' blocks 1 ↔ w ∈ preorderSummarySet B blocks 1
      rw [Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB',
        Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB]
      refine exists_congr (fun C => and_congr_right (fun hC => ?_))
      rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge
            hB huv hedge C).1 (hnot_same C hC)]
    rw [hS_eq] at hLCA'
    obtain ⟨hboth, hnot⟩ := part_rightRot_restrict hB hLCA huv hedge hLCA'
    constructor
    · rintro ⟨_, huS, hvS⟩
      obtain ⟨hedge_T, hrot_T⟩ := hboth ⟨huS, hvS⟩
      obtain ⟨hfuv, hedge_G, hrot_G⟩ :=
        Solution.BucketB3PostEscape.Internal57.map_isRightRotEdge_and_rotateRightEdge
          hT_bst hmono huv hedge_T
      refine ⟨hfuv, hedge_G, ?_⟩
      unfold blockRootSummaryBST preorderSummaryBST
      rw [hS_eq, hrot_T]
      exact hrot_G
    · intro hneg
      have hnot_in : ¬ (u ∈ (preorderSummarySet B blocks 1 : Set ℕ) ∧
          v ∈ (preorderSummarySet B blocks 1 : Set ℕ)) :=
        fun ⟨huS, hvS⟩ => hneg ⟨hq, huS, hvS⟩
      have htree : preorderSummaryBST B' blocks 1 = preorderSummaryBST B blocks 1 := by
        unfold preorderSummaryBST
        rw [hS_eq]
        exact hnot hnot_in
      simp only [blockRootSummaryBST, htree]

private theorem listRank1_getElem_of_nodup {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → ∀ {j : ℕ} (hj : j < xs.length),
      listRank1 xs xs[j] = j + 1
  | [], _, _, hj => by simp at hj
  | y :: ys, hnd, 0, _ => by simp [listRank1]
  | y :: ys, hnd, j + 1, hj => by
    rw [List.nodup_cons] at hnd
    have hj' : j < ys.length := by simp at hj; omega
    have hne : ys[j] ≠ y := fun h => hnd.1 (h ▸ List.getElem_mem hj')
    have ih := listRank1_getElem_of_nodup hnd.2 hj'
    simp [listRank1, hne, ih]

private theorem map_congr_mem {α β : Type} {f g : α → β} :
    ∀ {t : BinaryTree α}, (∀ x ∈ t, f x = g x) → t.map f = t.map g
  | .nil, _ => rfl
  | .node k l r, h => by
    simp only [BinaryTree.map,
      h k .here,
      map_congr_mem (fun x hx => h x (.left hx)),
      map_congr_mem (fun x hx => h x (.right hx))]

private theorem eq_of_pairwise_lt_mem_iff {α : Type} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hm b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hm a).mp List.mem_cons_self) List.not_mem_nil
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha := (hm a).mp List.mem_cons_self
        have hb := (hm b).mpr List.mem_cons_self
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha'
        · rfl
        · rcases hb with rfl | hb'
          · rfl
          · exact absurd (lt_trans (h₁.1 b hb') (h₂.1 a ha')) (lt_irrefl a)
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      by_cases hxa : x = a
      · subst hxa
        exact ⟨fun hx => absurd (h₁.1 x hx) (lt_irrefl x),
          fun hx => absurd (h₂.1 x hx) (lt_irrefl x)⟩
      · simpa [List.mem_cons, hxa] using hm x

private theorem pairwise_lt_range' (a n : ℕ) : (List.range' a n).Pairwise (· < ·) := by
  induction n generalizing a with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    change (a :: List.range' (a + 1) n).Pairwise (· < ·)
    rw [List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih (a + 1)⟩
    rcases List.mem_range'.mp hx with ⟨i, _, rfl⟩
    omega

/-- Bonus lemma: for `D = 1`, `normalizeBST (preorderSummaryBST B blocks 1)` coincides literally
with `blockRootSummaryBST B blocks` (since `subblockIndex1 blocks` is strictly monotone on the
`blocks.length` block roots and surjects onto `{1, ..., blocks.length}`). -/
theorem normalizeBST_preorderSummaryBST_one_eq_blockRootSummaryBST (N : ℕ) (hN : 1 ≤ N)
    (B : BinaryTree ℕ) (hB : B.IsBST) (hkB : keyFinset B = Finset.Icc 1 N)
    (blocks : List IntervalBlock) (hPart : IsContiguousBlockPartition N blocks) :
    normalizeBST (preorderSummaryBST B blocks 1) = blockRootSummaryBST B blocks := by
  obtain ⟨_, hT_bst, _, hmono, _, _, hG_bst, hkG⟩ :=
    part_one_aux N hN B hB hkB blocks hPart
  set T := preorderSummaryBST B blocks 1
  set f := subblockIndex1 blocks
  have hG_kl : (T.map f).toKeyList = List.range' 1 blocks.length := by
    apply eq_of_pairwise_lt_mem_iff
      ((SplayTree.IsBST_iff_toKeyList_sorted _).mp hG_bst)
      (pairwise_lt_range' 1 blocks.length)
    intro x
    rw [← BinaryTree.mem_iff_mem_toKeyList,
      Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset]
    rw [hkG, Finset.mem_Icc, List.mem_range']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [Solution.BucketB3PostEscape.Internal57.toKeyList_map] at hG_kl
  have hnd : T.toKeyList.Nodup :=
    ((SplayTree.IsBST_iff_toKeyList_sorted T).mp hT_bst).imp ne_of_lt
  unfold normalizeBST blockRootSummaryBST
  apply map_congr_mem
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (BinaryTree.mem_iff_mem_toKeyList.mp hx)
  rw [listRank1_getElem_of_nodup hnd hj]
  have hget : (T.toKeyList.map f)[j]'(by simpa using hj) =
      (List.range' 1 blocks.length)[j]'(by rw [← hG_kl]; simpa using hj) := by
    simp [hG_kl]
  rw [List.getElem_map, List.getElem_range'] at hget
  dsimp only [f] at hget
  omega


/-! ## Section 2: General Finite Key Sets in Proposition 4.2 (`prop_4_2_right_reach_general`) -/

private theorem map_map_tree {α β γ : Type} (f : α → β) (g : β → γ) :
    ∀ t : BinaryTree α, (t.map f).map g = t.map (fun x => g (f x))
  | .nil => rfl
  | .node k l r => by simp [BinaryTree.map, map_map_tree f g l, map_map_tree f g r]

private theorem map_id_of_eq {α : Type} {f : α → α} :
    ∀ {t : BinaryTree α}, (∀ x ∈ t, f x = x) → t.map f = t
  | .nil, _ => rfl
  | .node k l r, h => by
    simp only [BinaryTree.map, h k .here,
      map_id_of_eq (fun x hx => h x (.left hx)),
      map_id_of_eq (fun x hx => h x (.right hx))]

private theorem maxKey?_map {α β : Type} (f : α → β) :
    ∀ t : BinaryTree α, (t.map f).maxKey? = t.maxKey?.map f
  | .nil => rfl
  | .node k l r => by
    simp only [BinaryTree.map, BinaryTree.maxKey?, maxKey?_map f r]
    cases r.maxKey? <;> rfl

private theorem subtreeAtKey_map {α β : Type} [LinearOrder α] [LinearOrder β]
    {f : α → β} :
    ∀ {t : BinaryTree α}, t.IsBST →
      (∀ a ∈ t, ∀ b ∈ t, a < b → f a < f b) →
      ∀ {v : α}, v ∈ t →
      subtreeAtKey (t.map f) (f v) = (subtreeAtKey t v).map f
  | .nil, _, _, _, hv => nomatch hv
  | .node k l r, ht, hf, v, hv => by
    rcases lt_trichotomy v k with hvk | rfl | hkv
    · have hvl : v ∈ l := by
        rcases BinaryTree.mem_node_iff.mp hv with rfl | h | h
        · exact absurd rfl (ne_of_lt hvk)
        · exact h
        · exact absurd hvk (not_lt_of_gt (gt_of_IsBST_right l k r ht h))
      have hfvk : f v < f k := hf v hv k .here hvk
      simp only [BinaryTree.map, subtreeAtKey, hvk, hfvk, ↓reduceIte]
      exact subtreeAtKey_map (IsBST_left_of_IsBST ht)
        (fun a ha b hb => hf a (.left ha) b (.left hb)) hvl
    · simp [BinaryTree.map, subtreeAtKey]
    · have hvr : v ∈ r := by
        rcases BinaryTree.mem_node_iff.mp hv with rfl | h | h
        · exact absurd rfl (ne_of_gt hkv)
        · exact absurd hkv (not_lt_of_gt (lt_of_IsBST_left l k r ht h))
        · exact h
      have hfkv : f k < f v := hf k .here v hv hkv
      simp only [BinaryTree.map, subtreeAtKey, not_lt_of_gt hkv, hkv,
        not_lt_of_gt hfkv, hfkv, ↓reduceIte]
      exact subtreeAtKey_map (IsBST_right_of_IsBST ht)
        (fun a ha b hb => hf a (.right ha) b (.right hb)) hvr

private theorem rightReachOpt_some_of_mem {α : Type} [LinearOrder α]
    {t : BinaryTree α} (ht : t.IsBST) {v : α} (hv : v ∈ t) :
    ∃ r ∈ t, rightReachOpt t v = some r := by
  have hmax_ne : ∀ (s : BinaryTree α), s ≠ .nil → ∃ r ∈ s, s.maxKey? = some r := by
    intro s
    induction s with
    | nil => intro h; exact absurd rfl h
    | node k l r _ ihr =>
      intro _
      cases r with
      | nil => exact ⟨k, .here, rfl⟩
      | node rk rl rr =>
        obtain ⟨m, hm, hmk⟩ := ihr (by simp)
        refine ⟨m, .right hm, ?_⟩
        change (match (BinaryTree.node rk rl rr).maxKey? with
          | none => some k
          | some m => some m) = some m
        rw [hmk]
  have hsub_ne : subtreeAtKey t v ≠ .nil ∧ ∀ x ∈ subtreeAtKey t v, x ∈ t := by
    induction t with
    | nil => cases hv
    | node k l r ihl ihr =>
      rcases lt_trichotomy v k with hvk | rfl | hkv
      · have hvl : v ∈ l := by
          rcases BinaryTree.mem_node_iff.mp hv with rfl | h | h
          · exact absurd rfl (ne_of_lt hvk)
          · exact h
          · exact absurd hvk (not_lt_of_gt (gt_of_IsBST_right l k r ht h))
        obtain ⟨hne, hmem⟩ := ihl (IsBST_left_of_IsBST ht) hvl
        simp only [subtreeAtKey, hvk, ↓reduceIte]
        exact ⟨hne, fun x hx => .left (hmem x hx)⟩
      · simp only [subtreeAtKey, lt_irrefl, ↓reduceIte]
        exact ⟨by simp, fun _ hx => hx⟩
      · have hvr : v ∈ r := by
          rcases BinaryTree.mem_node_iff.mp hv with rfl | h | h
          · exact absurd rfl (ne_of_gt hkv)
          · exact absurd hkv (not_lt_of_gt (lt_of_IsBST_left l k r ht h))
          · exact h
        obtain ⟨hne, hmem⟩ := ihr (IsBST_right_of_IsBST ht) hvr
        simp only [subtreeAtKey, not_lt_of_gt hkv, hkv, ↓reduceIte]
        exact ⟨hne, fun x hx => .right (hmem x hx)⟩
  obtain ⟨r, hr, hmk⟩ := hmax_ne (subtreeAtKey t v) hsub_ne.1
  exact ⟨r, hsub_ne.2 r hr, hmk⟩

private theorem rightRotReachable_map {α β : Type} [LinearOrder α] [LinearOrder β]
    {f : α → β} {t₁ t₂ : BinaryTree α} (ht₁ : t₁.IsBST)
    (hf : ∀ a ∈ t₁, ∀ b ∈ t₁, a < b → f a < f b)
    (hreach : RightRotReachable t₁ t₂) :
    RightRotReachable (t₁.map f) (t₂.map f) := by
  have haux : ∀ {b : BinaryTree α}, RightRotReachable t₁ b →
      b.IsBST ∧ (∀ x, x ∈ b ↔ x ∈ t₁) ∧ RightRotReachable (t₁.map f) (b.map f) := by
    intro b hr
    induction hr with
    | refl => exact ⟨ht₁, fun _ => Iff.rfl, .refl⟩
    | tail _ hstep ih =>
      obtain ⟨hmid_bst, hmid_mem, hmid_reach⟩ := ih
      rcases hstep with ⟨x, y, hxy, hedge, rfl⟩
      have hmid_f : ∀ a ∈ _, ∀ c ∈ _, a < c → f a < f c :=
        fun a ha c hc => hf a ((hmid_mem a).mp ha) c ((hmid_mem c).mp hc)
      obtain ⟨hfxy, hedge_f, hrot_f⟩ :=
        Solution.BucketB3PostEscape.Internal57.map_isRightRotEdge_and_rotateRightEdge
          hmid_bst hmid_f hxy hedge
      refine ⟨Solution.BucketB3PostEscape.Internal57.rotateRightEdge_isBST hmid_bst x y,
        fun w => (Solution.BucketB3PostEscape.Internal57.mem_rotateRightEdge_iff _ x y w).trans
          (hmid_mem w),
        hmid_reach.tail ⟨f x, f y, hfxy, hedge_f, hrot_f⟩⟩
  exact (haux hreach).2.2

/-- **Proposition 4.2** (`prop:right-reach`, general finite key sets):
For any two BSTs `t₁, t₂` on the same finite key set in an arbitrary `LinearOrder α`
(including empty trees), `t₂` is reachable from `t₁` by zero or more right rotations if and only
if `R_{t₁}(v) ≤ R_{t₂}(v)` for every key `v ∈ t₁`. -/
theorem prop_4_2_right_reach_general {α : Type} [LinearOrder α]
    (t₁ t₂ : BinaryTree α) (ht₁ : t₁.IsBST) (ht₂ : t₂.IsBST)
    (hkeys : ∀ v : α, v ∈ t₁ ↔ v ∈ t₂) :
    RightRotReachable t₁ t₂ ↔ RightReachLe t₁ t₂ := by
  classical
  cases t₁ with
  | nil =>
    have ht₂_nil : t₂ = .nil := by
      cases t₂ with
      | nil => rfl
      | node k _ _ => exact nomatch ((hkeys k).mpr .here)
    subst ht₂_nil
    constructor
    · intro _ v hv; cases hv
    · intro _; exact .refl
  | node k₀ l₀ r₀ =>
    set t₁ : BinaryTree α := .node k₀ l₀ r₀
    set keys : List α := t₁.toKeyList
    set n : ℕ := keys.length
    have hn : 1 ≤ n := by
      have hk₀ : k₀ ∈ keys := BinaryTree.mem_iff_mem_toKeyList.mp .here
      cases h : keys with
      | nil => rw [h] at hk₀; cases hk₀
      | cons _ _ => simp [n, h]
    have hpw : keys.Pairwise (· < ·) := (SplayTree.IsBST_iff_toKeyList_sorted t₁).mp ht₁
    have hnd : keys.Nodup := hpw.imp ne_of_lt
    have hpw_idx : ∀ {i j : ℕ} (hi : i < n) (hj : j < n), i < j → keys[i] < keys[j] :=
      fun hi hj hij => (List.pairwise_iff_getElem.mp hpw) _ _ hi hj hij
    let f : α → ℕ := listRank1 keys
    let g : ℕ → α := fun i => (keys[i - 1]?).getD k₀
    have hf_get : ∀ {j : ℕ} (hj : j < n), f keys[j] = j + 1 :=
      fun hj => listRank1_getElem_of_nodup hnd hj
    have hg_get : ∀ {j : ℕ} (hj : j < n), g (j + 1) = keys[j] := by
      intro j hj
      simp [g, List.getElem?_eq_getElem hj]
    have hf_mono : ∀ a ∈ t₁, ∀ b ∈ t₁, a < b → f a < f b := by
      intro a ha b hb hab
      obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp (BinaryTree.mem_iff_mem_toKeyList.mp ha)
      obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp (BinaryTree.mem_iff_mem_toKeyList.mp hb)
      rw [hf_get hia, hf_get hib]
      rcases lt_trichotomy ia ib with hlt | rfl | hgt
      · omega
      · exact absurd hab (lt_irrefl _)
      · exact absurd (lt_trans hab (hpw_idx hib hia hgt)) (lt_irrefl _)
    have hf_mono₂ : ∀ a ∈ t₂, ∀ b ∈ t₂, a < b → f a < f b :=
      fun a ha b hb => hf_mono a ((hkeys a).mpr ha) b ((hkeys b).mpr hb)
    have hgf : ∀ x ∈ t₁, g (f x) = x := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (BinaryTree.mem_iff_mem_toKeyList.mp hx)
      rw [hf_get hj, hg_get hj]
    set u₁ := t₁.map f
    set u₂ := t₂.map f
    have hu₁ : u₁.IsBST :=
      Solution.BucketB3PostEscape.Internal57.map_isBST_of_strictMonoOn ht₁ hf_mono
    have hu₂ : u₂.IsBST :=
      Solution.BucketB3PostEscape.Internal57.map_isBST_of_strictMonoOn ht₂ hf_mono₂
    have hku₁ : keyFinset u₁ = Finset.Icc 1 n := by
      ext i
      rw [← Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset,
        Solution.BucketB3PostEscape.Internal57.mem_map_iff, Finset.mem_Icc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (BinaryTree.mem_iff_mem_toKeyList.mp hx)
        have hjn : j < n := hj
        rw [hf_get hjn]; omega
      · rintro ⟨hi1, hin⟩
        have hj : i - 1 < n := by omega
        refine ⟨keys[i - 1], BinaryTree.mem_iff_mem_toKeyList.mpr (List.getElem_mem hj), ?_⟩
        rw [hf_get hj]; omega
    have hku₂ : keyFinset u₂ = Finset.Icc 1 n := by
      ext i
      rw [← hku₁,
        ← Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset,
        ← Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset,
        Solution.BucketB3PostEscape.Internal57.mem_map_iff,
        Solution.BucketB3PostEscape.Internal57.mem_map_iff]
      exact exists_congr (fun x => and_congr_left (fun _ => (hkeys x).symm))
    have hg_mono : ∀ a ∈ u₁, ∀ b ∈ u₁, a < b → g a < g b := by
      intro a ha b hb hab
      have haI := Finset.mem_Icc.mp
        (hku₁ ▸ (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset u₁ a).mp ha)
      have hbI := Finset.mem_Icc.mp
        (hku₁ ▸ (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset u₁ b).mp hb)
      have hia : a - 1 < n := by omega
      have hib : b - 1 < n := by omega
      have hga : g a = keys[a - 1] := by
        simpa [Nat.sub_add_cancel haI.1] using hg_get hia
      have hgb : g b = keys[b - 1] := by
        simpa [Nat.sub_add_cancel hbI.1] using hg_get hib
      rw [hga, hgb]
      exact hpw_idx hia hib (by omega)
    have hreach_iff : RightRotReachable t₁ t₂ ↔ RightRotReachable u₁ u₂ := by
      constructor
      · exact rightRotReachable_map ht₁ hf_mono
      · intro hru
        have hback := rightRotReachable_map hu₁ hg_mono hru
        have heq₁ : u₁.map g = t₁ := by
          rw [map_map_tree]
          exact map_id_of_eq hgf
        have heq₂ : u₂.map g = t₂ := by
          rw [map_map_tree]
          exact map_id_of_eq (fun x hx => hgf x ((hkeys x).mpr hx))
        rwa [heq₁, heq₂] at hback
    have hrr_eq₁ : ∀ {v r : α}, v ∈ t₁ → rightReachOpt t₁ v = some r →
        rightReach u₁ (f v) = f r := by
      intro v r hv hr
      unfold rightReach
      rw [subtreeAtKey_map ht₁ hf_mono hv, maxKey?_map]
      change ((rightReachOpt t₁ v).map f).getD 0 = f r
      rw [hr]; rfl
    have hrr_eq₂ : ∀ {v r : α}, v ∈ t₂ → rightReachOpt t₂ v = some r →
        rightReach u₂ (f v) = f r := by
      intro v r hv hr
      unfold rightReach
      rw [subtreeAtKey_map ht₂ hf_mono₂ hv, maxKey?_map]
      change ((rightReachOpt t₂ v).map f).getD 0 = f r
      rw [hr]; rfl
    have hle_iff : RightReachLe t₁ t₂ ↔
        ∀ i ∈ Finset.Icc 1 n, rightReach u₁ i ≤ rightReach u₂ i := by
      constructor
      · intro hrl i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
        have hj : i - 1 < n := by omega
        set v := keys[i - 1]
        have hv₁ : v ∈ t₁ := BinaryTree.mem_iff_mem_toKeyList.mpr (List.getElem_mem hj)
        have hfv : f v = i := by rw [hf_get hj]; omega
        obtain ⟨r₁, r₂, hr₁, hr₂, hle⟩ := hrl v hv₁
        obtain ⟨r₁', hr₁'_mem, hr₁'⟩ := rightReachOpt_some_of_mem ht₁ hv₁
        obtain ⟨r₂', hr₂'_mem, hr₂'⟩ := rightReachOpt_some_of_mem ht₂ ((hkeys v).mp hv₁)
        rw [hr₁] at hr₁'; injection hr₁' with heq1; subst heq1
        rw [hr₂] at hr₂'; injection hr₂' with heq2; subst heq2
        rw [← hfv, hrr_eq₁ hv₁ hr₁, hrr_eq₂ ((hkeys v).mp hv₁) hr₂]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hf_mono r₁ hr₁'_mem r₂ ((hkeys r₂).mpr hr₂'_mem) hlt)
      · intro hru v hv₁
        obtain ⟨r₁, hr₁_mem, hr₁⟩ := rightReachOpt_some_of_mem ht₁ hv₁
        obtain ⟨r₂, hr₂_mem, hr₂⟩ := rightReachOpt_some_of_mem ht₂ ((hkeys v).mp hv₁)
        refine ⟨r₁, r₂, hr₁, hr₂, ?_⟩
        have hfv_in : f v ∈ Finset.Icc 1 n := by
          rw [← hku₁, ← Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset,
            Solution.BucketB3PostEscape.Internal57.mem_map_iff]
          exact ⟨v, hv₁, rfl⟩
        have hle_f := hru (f v) hfv_in
        rw [hrr_eq₁ hv₁ hr₁, hrr_eq₂ ((hkeys v).mp hv₁) hr₂] at hle_f
        by_contra hnot
        have hlt : r₂ < r₁ := lt_of_not_ge hnot
        exact absurd (hf_mono r₂ ((hkeys r₂).mpr hr₂_mem) r₁ hr₁_mem hlt) (not_lt_of_ge hle_f)
    rw [hreach_iff, hle_iff]
    exact Solution.TamariPreorder.prop_4_1_right_reach n hn u₁ u₂ hu₁ hu₂ hku₁ hku₂


/-! ## Section 3: Sharp Cascade Constant `18` (`thm_4_1_mod2_cascade_sharp`, `thm_4_1_mod2_cascade_18`) -/

private def posOfKey {α : Type} [LinearOrder α] : BinaryTree α → α → List Dir
  | .nil, _ => []
  | .node k l r, v =>
    if v < k then .L :: posOfKey l v
    else if k < v then .R :: posOfKey r v
    else []

private theorem subtreeAtPosGen_posOfKey {α : Type} [LinearOrder α] (B : BinaryTree α) (v : α) :
    SplayDeque.Direct.subtreeAtPosGen B (posOfKey B v) = subtreeAtKey B v := by
  induction B with
  | nil => rfl
  | node k l r ihl ihr =>
    simp only [posOfKey, subtreeAtKey]
    split_ifs <;> simp [SplayDeque.Direct.subtreeAtPosGen, ihl, ihr]

private theorem eraseKeys_num_nodes {α : Type} (B : BinaryTree α) :
    (SplayDeque.Direct.eraseKeys B).num_nodes = B.num_nodes := by
  induction B with
  | nil => rfl
  | node _ l r ihl ihr =>
    simp [SplayDeque.Direct.eraseKeys, BinaryTree.num_nodes, ihl, ihr]

private theorem eraseKeys_subtreeAtPosGen {α : Type} (B : BinaryTree α) (pos : List Dir) :
    SplayDeque.Direct.subtreeAtPos (SplayDeque.Direct.eraseKeys B) pos =
      SplayDeque.Direct.eraseKeys (SplayDeque.Direct.subtreeAtPosGen B pos) := by
  induction pos generalizing B with
  | nil => cases B <;> rfl
  | cons d rest ih =>
    cases B with
    | nil => cases d <;> rfl
    | node _ _ _ => cases d <;> exact ih _

private theorem eraseKeys_applyAtPosGen {α : Type} (B : BinaryTree α) (pos : List Dir)
    (fA : BinaryTree α → BinaryTree α) (fU : BinaryTree Unit → BinaryTree Unit)
    (hf : ∀ s, SplayDeque.Direct.eraseKeys (fA s) = fU (SplayDeque.Direct.eraseKeys s)) :
    SplayDeque.Direct.eraseKeys (SplayDeque.Direct.applyAtPosGen fA B pos) =
      SplayDeque.Direct.applyAtPos fU (SplayDeque.Direct.eraseKeys B) pos := by
  induction pos generalizing B with
  | nil => cases B <;> exact hf _
  | cons d rest ih =>
    cases B with
    | nil => cases d <;> rfl
    | node _ _ _ =>
      cases d <;> simp [SplayDeque.Direct.applyAtPosGen, SplayDeque.Direct.applyAtPos,
        SplayDeque.Direct.eraseKeys, ih _]

private theorem eraseKeys_applyAtLeftDepthGen {α : Type} (B : BinaryTree α) (g : ℕ)
    (fA : BinaryTree α → BinaryTree α) (fU : BinaryTree Unit → BinaryTree Unit)
    (hf : ∀ s, SplayDeque.Direct.eraseKeys (fA s) = fU (SplayDeque.Direct.eraseKeys s)) :
    SplayDeque.Direct.eraseKeys (SplayDeque.Direct.applyAtLeftDepthGen fA B g) =
      SplayDeque.Direct.applyAtLeftDepth fU (SplayDeque.Direct.eraseKeys B) g := by
  induction g generalizing B with
  | zero => cases B <;> exact hf _
  | succ g ih =>
    cases B with
    | nil => rfl
    | node _ l _ =>
      simp [SplayDeque.Direct.applyAtLeftDepthGen, SplayDeque.Direct.applyAtLeftDepth,
        SplayDeque.Direct.eraseKeys, ih l]

private theorem eraseKeys_rotateRight {α : Type} (B : BinaryTree α) :
    SplayDeque.Direct.eraseKeys B.rotateRight = (SplayDeque.Direct.eraseKeys B).rotateRight := by
  rcases B with _ | ⟨_, _ | ⟨_, _, _⟩, _⟩ <;> rfl

private theorem eraseKeys_execGappedCascadeAtRootGen {α : Type} (gaps : List ℕ)
    (B : BinaryTree α) :
    SplayDeque.Direct.eraseKeys (SplayDeque.Direct.execGappedCascadeAtRootGen B gaps) =
      SplayDeque.Direct.execGappedCascadeAtRoot (SplayDeque.Direct.eraseKeys B) gaps := by
  induction gaps generalizing B with
  | nil => exact eraseKeys_rotateRight B
  | cons g rest ih =>
    rcases B with _ | ⟨_, _ | ⟨_, a, _⟩, _⟩
    · rfl
    · rfl
    · simp only [SplayDeque.Direct.execGappedCascadeAtRootGen,
        SplayDeque.Direct.execGappedCascadeAtRoot, SplayDeque.Direct.eraseKeys]
      rw [eraseKeys_applyAtLeftDepthGen a g
        (fun s => SplayDeque.Direct.execGappedCascadeAtRootGen s rest)
        (fun s => SplayDeque.Direct.execGappedCascadeAtRoot s rest) ih]

private theorem mem_of_mem_subtreeAtKey_gen {α : Type} [LinearOrder α] (t : BinaryTree α)
    {v w : α} (hw : w ∈ subtreeAtKey t v) : w ∈ t := by
  induction t with
  | nil => cases hw
  | node k l r ihl ihr =>
    simp only [subtreeAtKey] at hw
    split_ifs at hw
    · exact .left (ihl hw)
    · exact .right (ihr hw)
    · exact hw

private theorem mem_of_mem_leftSpine_gen {α : Type} (t : BinaryTree α) {x : α}
    (hx : x ∈ leftSpine t) : x ∈ t := by
  induction t with
  | nil => simp [leftSpine] at hx
  | node _ l _ ihl _ =>
    simp only [leftSpine, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact .left (ihl h)
    · exact .here

private theorem leftSpine_length_le_num_nodes_gen {α : Type} (t : BinaryTree α) :
    (leftSpine t).length ≤ t.num_nodes := by
  induction t with
  | nil => simp [leftSpine, BinaryTree.num_nodes]
  | node _ l _ ihl _ =>
    simp only [leftSpine, List.length_append, List.length_singleton, BinaryTree.num_nodes]
    omega

private theorem subtreeAtKey_trans_gen {α : Type} [LinearOrder α] (t : BinaryTree α) {v w : α}
    (ht : t.IsBST) (hw : w ∈ subtreeAtKey t v) :
    subtreeAtKey t w = subtreeAtKey (subtreeAtKey t v) w := by
  induction t with
  | nil => cases hw
  | node k l r ihl ihr =>
    by_cases hv1 : v < k
    · simp only [subtreeAtKey, hv1, ↓reduceIte] at hw ⊢
      have hw1 : w < k := lt_of_IsBST_left l k r ht (mem_of_mem_subtreeAtKey_gen l hw)
      simp only [hw1, ↓reduceIte]
      exact ihl (IsBST_left_of_IsBST ht) hw
    · by_cases hv2 : k < v
      · simp only [subtreeAtKey, hv1, hv2, ↓reduceIte] at hw ⊢
        have hw2 : k < w := gt_of_IsBST_right l k r ht (mem_of_mem_subtreeAtKey_gen r hw)
        simp only [not_lt_of_gt hw2, hw2, ↓reduceIte]
        exact ihr (IsBST_right_of_IsBST ht) hw
      · simp only [subtreeAtKey, hv1, hv2, ↓reduceIte]

private theorem leftSpine_subtreeAtKey_of_mem {α : Type} [LinearOrder α] (S : BinaryTree α)
    (hS : S.IsBST) (m : ℕ) (hm : m < (leftSpine S).length) :
    leftSpine (subtreeAtKey S ((leftSpine S)[m])) = (leftSpine S).take (m + 1) := by
  induction S with
  | nil => simp [leftSpine] at hm
  | node k l r ihl _ =>
    have hlen : (leftSpine (.node k l r)).length = (leftSpine l).length + 1 := by simp [leftSpine]
    by_cases hml : m < (leftSpine l).length
    · have hget : (leftSpine (.node k l r))[m] = (leftSpine l)[m] := by
        simp [leftSpine, List.getElem_append_left hml]
      have hw_lt : (leftSpine l)[m] < k :=
        lt_of_IsBST_left l k r hS (mem_of_mem_leftSpine_gen l (List.getElem_mem hml))
      rw [hget]
      simp only [subtreeAtKey, hw_lt, ↓reduceIte, ihl (IsBST_left_of_IsBST hS) hml, leftSpine]
      rw [List.take_append_of_le_length (by omega)]
    · have hm_eq : m = (leftSpine l).length := by omega
      have hget : (leftSpine (.node k l r))[m] = k := by simp [leftSpine, hm_eq]
      rw [hget]
      simp [subtreeAtKey, leftSpine, hm_eq]

private theorem foldl_rotateRightEdge_left {α : Type} [LinearOrder α] (k0 : α)
    (L R : BinaryTree α) (ps : List (α × α)) (hlt : ∀ p ∈ ps, p.2 < k0) :
    ps.foldl (fun acc p => rotateRightEdge acc p.1 p.2) (.node k0 L R) =
      .node k0 (ps.foldl (fun acc p => rotateRightEdge acc p.1 p.2) L) R := by
  induction ps generalizing L with
  | nil => rfl
  | cons p rest ih =>
    have hp : p.2 < k0 := hlt p List.mem_cons_self
    simp only [List.foldl_cons, rotateRightEdge, hp, ↓reduceIte]
    exact ih _ (fun q hq => hlt q (List.mem_cons_of_mem p hq))

private theorem foldl_rotateRightEdge_right {α : Type} [LinearOrder α] (k0 : α)
    (L R : BinaryTree α) (ps : List (α × α)) (hgt : ∀ p ∈ ps, k0 < p.2) :
    ps.foldl (fun acc p => rotateRightEdge acc p.1 p.2) (.node k0 L R) =
      .node k0 L (ps.foldl (fun acc p => rotateRightEdge acc p.1 p.2) R) := by
  induction ps generalizing R with
  | nil => rfl
  | cons p rest ih =>
    have hp : k0 < p.2 := hgt p List.mem_cons_self
    simp only [List.foldl_cons, rotateRightEdge, not_lt_of_gt hp, hp, ↓reduceIte]
    exact ih _ (fun q hq => hgt q (List.mem_cons_of_mem p hq))

private theorem foldl_rotateRightEdge_posOfKey {α : Type} [LinearOrder α] (B : BinaryTree α)
    (hB : B.IsBST) (yTop : α) (ps : List (α × α))
    (hmem : ∀ p ∈ ps, p.2 ∈ subtreeAtKey B yTop) :
    ps.foldl (fun acc p => rotateRightEdge acc p.1 p.2) B =
      SplayDeque.Direct.applyAtPosGen
        (fun s => ps.foldl (fun acc p => rotateRightEdge acc p.1 p.2) s)
        B (posOfKey B yTop) := by
  induction B with
  | nil =>
    cases ps with
    | nil => rfl
    | cons p _ => exact nomatch (hmem p List.mem_cons_self)
  | node k0 L R ihL ihR =>
    by_cases hy : yTop < k0
    · simp only [subtreeAtKey, hy, ↓reduceIte] at hmem
      have hlt : ∀ p ∈ ps, p.2 < k0 :=
        fun p hp => lt_of_IsBST_left L k0 R hB (mem_of_mem_subtreeAtKey_gen L (hmem p hp))
      simp only [posOfKey, hy, ↓reduceIte, SplayDeque.Direct.applyAtPosGen]
      rw [foldl_rotateRightEdge_left k0 L R ps hlt, ihL (IsBST_left_of_IsBST hB) hmem]
    · by_cases hky : k0 < yTop
      · simp only [subtreeAtKey, hy, hky, ↓reduceIte] at hmem
        have hgt : ∀ p ∈ ps, k0 < p.2 :=
          fun p hp => gt_of_IsBST_right L k0 R hB (mem_of_mem_subtreeAtKey_gen R (hmem p hp))
        simp only [posOfKey, hy, hky, ↓reduceIte, SplayDeque.Direct.applyAtPosGen]
        rw [foldl_rotateRightEdge_right k0 L R ps hgt, ihR (IsBST_right_of_IsBST hB) hmem]
      · simp only [posOfKey, hy, hky, ↓reduceIte]; rfl

private theorem mem_of_mem_subtreeAtLeftDepthGen {α : Type} (t : BinaryTree α) (g : ℕ) {w : α}
    (hw : w ∈ SplayDeque.Direct.subtreeAtLeftDepthGen t g) : w ∈ t := by
  induction g generalizing t with
  | zero => cases t <;> exact hw
  | succ g ih =>
    cases t with
    | nil => cases hw
    | node _ l _ => exact .left (ih l hw)

private theorem subtreeAtLeftDepthGen_isBST {α : Type} [LinearOrder α] (t : BinaryTree α)
    (ht : t.IsBST) (g : ℕ) : (SplayDeque.Direct.subtreeAtLeftDepthGen t g).IsBST := by
  induction g generalizing t with
  | zero => cases t <;> exact ht
  | succ g ih =>
    cases t with
    | nil => exact SplayDeque.Direct.isBSTNil
    | node _ l _ => exact ih l (IsBST_left_of_IsBST ht)

private theorem leftSpine_subtreeAtLeftDepthGen {α : Type} (t : BinaryTree α) (g : ℕ)
    (hg : g ≤ (leftSpine t).length) :
    leftSpine (SplayDeque.Direct.subtreeAtLeftDepthGen t g) =
      (leftSpine t).take ((leftSpine t).length - g) := by
  induction g generalizing t with
  | zero => cases t <;> simp [SplayDeque.Direct.subtreeAtLeftDepthGen]
  | succ g ih =>
    cases t with
    | nil => simp [leftSpine] at hg
    | node _ l _ =>
      simp only [leftSpine, List.length_append, List.length_singleton] at hg ⊢
      simp only [SplayDeque.Direct.subtreeAtLeftDepthGen, ih l (by omega)]
      have heq : (leftSpine l).length + 1 - (g + 1) = (leftSpine l).length - g := by omega
      rw [heq, List.take_append_of_le_length (by omega)]

private theorem foldl_rotateRightEdge_leftDepth {α : Type} [LinearOrder α] (A : BinaryTree α)
    (hA : A.IsBST) (g : ℕ) (ps : List (α × α))
    (hmem : ∀ p ∈ ps, p.2 ∈ SplayDeque.Direct.subtreeAtLeftDepthGen A g) :
    ps.foldl (fun acc p => rotateRightEdge acc p.1 p.2) A =
      SplayDeque.Direct.applyAtLeftDepthGen
        (fun s => ps.foldl (fun acc p => rotateRightEdge acc p.1 p.2) s) A g := by
  induction g generalizing A with
  | zero => cases A <;> rfl
  | succ g ih =>
    cases A with
    | nil =>
      cases ps with
      | nil => rfl
      | cons p _ => exact nomatch (hmem p List.mem_cons_self)
    | node k0 L R =>
      simp only [SplayDeque.Direct.subtreeAtLeftDepthGen] at hmem
      have hlt : ∀ p ∈ ps, p.2 < k0 :=
        fun p hp => lt_of_IsBST_left L k0 R hA (mem_of_mem_subtreeAtLeftDepthGen L g (hmem p hp))
      simp only [SplayDeque.Direct.applyAtLeftDepthGen]
      rw [foldl_rotateRightEdge_left k0 L R ps hlt, ih L (IsBST_left_of_IsBST hA) hmem]

private theorem applyAtLeftDepthGen_congr {α : Type} (f₁ f₂ : BinaryTree α → BinaryTree α)
    (g : ℕ) (A : BinaryTree α)
    (h : f₁ (SplayDeque.Direct.subtreeAtLeftDepthGen A g) =
      f₂ (SplayDeque.Direct.subtreeAtLeftDepthGen A g)) :
    SplayDeque.Direct.applyAtLeftDepthGen f₁ A g =
      SplayDeque.Direct.applyAtLeftDepthGen f₂ A g := by
  induction g generalizing A with
  | zero => cases A <;> exact h
  | succ g ih =>
    cases A with
    | nil => rfl
    | node _ l _ => simp only [SplayDeque.Direct.applyAtLeftDepthGen]; rw [ih l h]

private theorem applyAtPosGen_congr {α : Type} (f₁ f₂ : BinaryTree α → BinaryTree α)
    (pos : List Dir) (B : BinaryTree α)
    (h : f₁ (SplayDeque.Direct.subtreeAtPosGen B pos) =
      f₂ (SplayDeque.Direct.subtreeAtPosGen B pos)) :
    SplayDeque.Direct.applyAtPosGen f₁ B pos = SplayDeque.Direct.applyAtPosGen f₂ B pos := by
  induction pos generalizing B with
  | nil => cases B <;> exact h
  | cons d rest ih =>
    cases B with
    | nil => cases d <;> rfl
    | node _ _ _ =>
      cases d <;> simp only [SplayDeque.Direct.applyAtPosGen,
        SplayDeque.Direct.subtreeAtPosGen] at h ⊢ <;> rw [ih _ h]

private theorem idx_le_of_gaps {k Δ' : ℕ} (idx : Fin k → ℕ)
    (hgaps : ∀ r₁ r₂ : Fin k, r₁.val + 1 = r₂.val →
      idx r₁ + 2 ≤ idx r₂ ∧ idx r₂ ≤ idx r₁ + Δ' + 2)
    (r₁ r₂ : Fin k) (hle : r₁.val ≤ r₂.val) : idx r₁ ≤ idx r₂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing r₂ with
  | zero =>
    have : r₁ = r₂ := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ d ih =>
    let rm : Fin k := ⟨r₁.val + d, by omega⟩
    have h1 := ih rm (by simp [rm]) (by simp [rm])
    have h2 := (hgaps rm r₂ (by simp [rm]; omega)).1
    omega

private theorem cascade_root_to_gaps {α : Type} [LinearOrder α] (Δ' m : ℕ) (S : BinaryTree α)
    (hS : S.IsBST) (pairs : List (α × α)) (idx : Fin (m + 1) → ℕ)
    (hlen : pairs.length = m + 1)
    (htop_idx : (leftSpine S).length = idx ⟨m, Nat.lt_succ_self m⟩ + 2)
    (hpairs : ∀ r : Fin (m + 1), ∃ h : idx r + 1 < (leftSpine S).length,
      pairs[r.val]? = some ((leftSpine S)[idx r], (leftSpine S)[idx r + 1]))
    (hgaps : ∀ r₁ r₂ : Fin (m + 1), r₁.val + 1 = r₂.val →
      idx r₁ + 2 ≤ idx r₂ ∧ idx r₂ ≤ idx r₁ + Δ' + 2) :
    ∃ gaps : List ℕ,
      gaps.length = m ∧
      SplayDeque.Direct.validGappedCascadeAtRoot Δ' (SplayDeque.Direct.eraseKeys S) gaps ∧
      pairs.foldl (fun acc p => rotateRightEdge acc p.1 p.2) S =
        SplayDeque.Direct.execGappedCascadeAtRootGen S gaps := by
  induction m generalizing S pairs with
  | zero =>
    let r0 : Fin 1 := ⟨0, Nat.lt_succ_self 0⟩
    rcases S with _ | ⟨y, _ | ⟨x, A, B⟩, C⟩
    · simp [leftSpine] at htop_idx
    · simp [leftSpine] at htop_idx
    · have hidx0 : idx r0 = (leftSpine A).length := by
        change (leftSpine (.node y (.node x A B) C)).length = idx r0 + 2 at htop_idx
        simp [leftSpine] at htop_idx; omega
      obtain ⟨_, hp0⟩ := hpairs r0
      rcases pairs with _ | ⟨p0, _ | _⟩
      · simp at hlen
      · simp only [r0, List.getElem?_cons_zero, Option.some.injEq] at hp0
        have hp0_eq : p0 = (x, y) := by
          have h0 : idx 0 = (leftSpine A).length := hidx0
          rw [hp0]; exact Prod.ext (by simp [leftSpine, h0]) (by simp [leftSpine, h0])
        subst hp0_eq
        refine ⟨[], rfl, ?_, ?_⟩
        · simp only [SplayDeque.Direct.validGappedCascadeAtRoot, SplayDeque.Direct.eraseKeys,
            SplayDeque.Direct.leftSpineLen]; omega
        · simp [rotateRightEdge, SplayDeque.Direct.execGappedCascadeAtRootGen,
            BinaryTree.rotateRight]
      · simp at hlen
  | succ m' ih =>
    let rLast : Fin (m' + 2) := ⟨m' + 1, Nat.lt_succ_self _⟩
    let rPrev : Fin (m' + 2) := ⟨m', by omega⟩
    have hg_step := hgaps rPrev rLast rfl
    rcases S with _ | ⟨yTop, _ | ⟨xTop, A, B⟩, C⟩
    · simp [leftSpine] at htop_idx
    · simp [leftSpine] at htop_idx
    · have hlen_A : (leftSpine A).length = idx rLast := by
        change (leftSpine (.node yTop (.node xTop A B) C)).length = idx rLast + 2 at htop_idx
        simp [leftSpine] at htop_idx; omega
      set g := idx rLast - (idx rPrev + 2)
      set S' := SplayDeque.Direct.subtreeAtLeftDepthGen A g
      have hS'_bst : S'.IsBST :=
        subtreeAtLeftDepthGen_isBST A (IsBST_left_of_IsBST (IsBST_left_of_IsBST hS)) g
      have hsp_S' : leftSpine S' = (leftSpine A).take (idx rPrev + 2) := by
        rw [leftSpine_subtreeAtLeftDepthGen A g (by omega)]; congr 1; omega
      have hlen_S' : (leftSpine S').length = idx rPrev + 2 := by
        rw [hsp_S', List.length_take]; omega
      have hpairs_split : pairs = pairs.take (m' + 1) ++ [(xTop, yTop)] := by
        obtain ⟨_, hlast_p⟩ := hpairs rLast
        change pairs[m' + 1]? = _ at hlast_p
        rw [List.getElem?_eq_getElem (by omega)] at hlast_p
        have hget : pairs[m' + 1]'(by omega) = (xTop, yTop) := by
          rw [Option.some.inj hlast_p]
          exact Prod.ext (by simp [leftSpine, hlen_A]) (by simp [leftSpine, hlen_A])
        have hdrop : pairs.drop (m' + 1) = [(xTop, yTop)] := by
          rw [← List.cons_getElem_drop_succ (h := by omega), hget,
            List.drop_eq_nil_of_le (by omega)]
        conv_lhs => rw [← List.take_append_drop (m' + 1) pairs, hdrop]
      set lowerPairs := pairs.take (m' + 1)
      let idx' : Fin (m' + 1) → ℕ := fun r => idx r.castSucc
      have hpairs' : ∀ r : Fin (m' + 1), ∃ h : idx' r + 1 < (leftSpine S').length,
          lowerPairs[r.val]? = some ((leftSpine S')[idx' r], (leftSpine S')[idx' r + 1]) := by
        intro r
        have hr_le : idx r.castSucc ≤ idx rPrev := idx_le_of_gaps idx hgaps r.castSucc rPrev (by
          simp [rPrev]; omega)
        refine ⟨by rw [hlen_S']; dsimp only [idx']; omega, ?_⟩
        obtain ⟨_, hpr⟩ := hpairs r.castSucc
        rw [List.getElem?_eq_getElem (by simp [lowerPairs]; omega),
          show lowerPairs[r.val]'(by simp [lowerPairs]; omega) = pairs[r.val]'(by omega) by
            simp [lowerPairs],
          ← List.getElem?_eq_getElem (by omega)]
        simpa only [Fin.val_castSucc] using hpr.trans (congrArg some (Prod.ext
          (by simp only [hsp_S', List.getElem_take]
              change (leftSpine (.node yTop (.node xTop A B) C))[idx r.castSucc]'_ =
                (leftSpine A)[idx r.castSucc]'_
              simp [leftSpine, List.getElem_append_left (by omega : idx r.castSucc < (leftSpine A).length)])
          (by simp only [hsp_S', List.getElem_take]
              change (leftSpine (.node yTop (.node xTop A B) C))[idx r.castSucc + 1]'_ =
                (leftSpine A)[idx r.castSucc + 1]'_
              simp [leftSpine,
                List.getElem_append_left (by omega : idx r.castSucc + 1 < (leftSpine A).length)])))
      obtain ⟨restGaps, hrg_len, hrg_val, hrg_exec⟩ :=
        ih S' hS'_bst lowerPairs idx' (by simp [lowerPairs]; omega) hlen_S' hpairs'
          (fun r₁ r₂ h => hgaps r₁.castSucc r₂.castSucc h)
      refine ⟨g :: restGaps, by simp [hrg_len], ?_, ?_⟩
      · refine ⟨by omega, ?_⟩
        have hek_sub : SplayDeque.Direct.subtreeAtLeftDepth (SplayDeque.Direct.eraseKeys A) g =
            SplayDeque.Direct.eraseKeys S' := by
          dsimp [S']; clear * -
          induction g generalizing A with
          | zero => cases A <;> rfl
          | succ g ih => cases A with | nil => rfl | node _ l _ => exact ih l
        rw [hek_sub]; exact hrg_val
      · rw [hpairs_split, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hmem_S' : ∀ p ∈ lowerPairs, p.2 ∈ S' := by
          intro p hp
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          obtain ⟨hlt_i, hpi⟩ := hpairs' ⟨i, by simp [lowerPairs] at hi; omega⟩
          rw [List.getElem?_eq_getElem hi] at hpi
          rw [Option.some.inj hpi]
          exact mem_of_mem_leftSpine_gen S' (List.getElem_mem hlt_i)
        have hlt_xTop : ∀ p ∈ lowerPairs, p.2 < xTop := fun p hp =>
          lt_of_IsBST_left A xTop B (IsBST_left_of_IsBST hS)
            (mem_of_mem_subtreeAtLeftDepthGen A g (hmem_S' p hp))
        have hlt_yTop : ∀ p ∈ lowerPairs, p.2 < yTop := fun p hp =>
          lt_trans (hlt_xTop p hp) (lt_of_IsBST_left (.node xTop A B) yTop C hS .here)
        rw [foldl_rotateRightEdge_left yTop (.node xTop A B) C lowerPairs hlt_yTop,
          foldl_rotateRightEdge_left xTop A B lowerPairs hlt_xTop,
          foldl_rotateRightEdge_leftDepth A (IsBST_left_of_IsBST (IsBST_left_of_IsBST hS))
            g lowerPairs hmem_S',
          applyAtLeftDepthGen_congr
            (fun s => lowerPairs.foldl (fun acc p => rotateRightEdge acc p.1 p.2) s)
            (fun s => SplayDeque.Direct.execGappedCascadeAtRootGen s restGaps)
            g A hrg_exec]
        simp [rotateRightEdge, SplayDeque.Direct.execGappedCascadeAtRootGen]

private theorem isBST_foldl_rotateRightEdge {α : Type} [LinearOrder α]
    (B : BinaryTree α) (hB : B.IsBST) (ps : List (α × α)) :
    (ps.foldl (fun acc p => rotateRightEdge acc p.1 p.2) B).IsBST := by
  induction ps generalizing B with
  | nil => exact hB
  | cons p rest ih =>
    exact ih _ (Solution.BucketB3PostEscape.Internal57.rotateRightEdge_isBST hB p.1 p.2)

private theorem traj_to_rightRotSeq {α : Type} [LinearOrder α] (Δ' k : ℕ)
    (B : BinaryTree α) (traj : List (RightCascadeTrajStep α))
    (hB : B.IsBST) (htraj : ValidRightCascadeTraj Δ' k B traj) :
    ∃ seq : List SplayDeque.Direct.RightRotOp,
      SplayDeque.Direct.ValidRightRotSeq Δ' k (SplayDeque.Direct.eraseKeys B) seq ∧
      SplayDeque.Direct.countGappedCascades seq = countCascadeBatches traj := by
  induction traj generalizing B with
  | nil => exact ⟨[], trivial, rfl⟩
  | cons step rest ih =>
    cases step with
    | singleRot x y =>
      rcases htraj with ⟨_, hedge, hrest⟩
      have hB' : (rotateRightEdge B x y).IsBST :=
        Solution.BucketB3PostEscape.Internal57.rotateRightEdge_isBST hB x y
      obtain ⟨seqRest, hvRest, hcRest⟩ := ih (rotateRightEdge B x y) hB' hrest
      let pos := posOfKey B y
      rcases hedge with ⟨A, M, R, _, hsub⟩
      have hval1 : SplayDeque.Direct.validRightRotOp Δ' k
          (SplayDeque.Direct.eraseKeys B) (.single pos) := by
        dsimp only [SplayDeque.Direct.validRightRotOp]
        rw [eraseKeys_subtreeAtPosGen, subtreeAtPosGen_posOfKey, hsub]
        simp only [SplayDeque.Direct.eraseKeys, SplayDeque.Direct.leftSpineLen]; omega
      have hexec1 : SplayDeque.Direct.execRightRotOp (SplayDeque.Direct.eraseKeys B) (.single pos) =
          SplayDeque.Direct.eraseKeys (rotateRightEdge B x y) := by
        have hrot_pos : rotateRightEdge B x y =
            SplayDeque.Direct.applyAtPosGen BinaryTree.rotateRight B pos := by
          have hf := foldl_rotateRightEdge_posOfKey B hB y [(x, y)] (fun p hp => by
            simp only [List.mem_singleton] at hp; subst hp; rw [hsub]; exact .here)
          simp only [List.foldl_cons, List.foldl_nil] at hf
          rw [hf]
          refine applyAtPosGen_congr _ _ pos B ?_
          rw [subtreeAtPosGen_posOfKey, hsub]
          simp [rotateRightEdge, BinaryTree.rotateRight]
        rw [hrot_pos, eraseKeys_applyAtPosGen B pos _ _ eraseKeys_rotateRight]; rfl
      exact ⟨.single pos :: seqRest, ⟨hval1, hexec1.symm ▸ hvRest⟩, hcRest⟩
    | cascadeBatch pairs =>
      rcases htraj with ⟨hcasc, hrest⟩
      have hB' : (execRightCascadeBatch B pairs).IsBST := isBST_foldl_rotateRightEdge B hB pairs
      obtain ⟨seqRest, hvRest, hcRest⟩ := ih (execRightCascadeBatch B pairs) hB' hrest
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hcasc.1; omega⟩
      rcases hcasc with ⟨_, hlen, top, _, idx, hpairs, hgaps⟩
      let rTop : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      obtain ⟨hjTop, _⟩ := hpairs rTop
      have hS0_bst := Solution.BucketB3PostEscape.Internal57.subtreeAtKey_isBST hB top
      let yTop := (leftSpine (subtreeAtKey B top))[idx rTop + 1]
      have hyTop_S0 : yTop ∈ subtreeAtKey B top :=
        mem_of_mem_leftSpine_gen _ (List.getElem_mem hjTop)
      let S := subtreeAtKey B yTop
      have hS_bst := Solution.BucketB3PostEscape.Internal57.subtreeAtKey_isBST hB yTop
      have hsp_S : leftSpine S = (leftSpine (subtreeAtKey B top)).take (idx rTop + 2) := by
        rw [show S = subtreeAtKey (subtreeAtKey B top) yTop from
          subtreeAtKey_trans_gen B hB hyTop_S0]
        exact leftSpine_subtreeAtKey_of_mem _ hS0_bst (idx rTop + 1) hjTop
      have hlen_S : (leftSpine S).length = idx rTop + 2 := by rw [hsp_S, List.length_take]; omega
      have hpairs_S : ∀ r : Fin (m + 1), ∃ h : idx r + 1 < (leftSpine S).length,
          pairs[r.val]? = some ((leftSpine S)[idx r], (leftSpine S)[idx r + 1]) := by
        intro r
        have hr_le : idx r ≤ idx rTop := idx_le_of_gaps idx hgaps r rTop (by simp [rTop]; omega)
        refine ⟨by rw [hlen_S]; omega, ?_⟩
        obtain ⟨_, hpr⟩ := hpairs r
        rw [hpr]; congr 1; exact Prod.ext (by simp [hsp_S]) (by simp [hsp_S])
      obtain ⟨gaps, hg_len, hg_val, hg_exec⟩ :=
        cascade_root_to_gaps Δ' m S hS_bst pairs idx hlen hlen_S hpairs_S hgaps
      let pos := posOfKey B yTop
      have hval1 : SplayDeque.Direct.validRightRotOp Δ' (m + 1)
          (SplayDeque.Direct.eraseKeys B) (.cascade pos gaps) :=
        ⟨by omega, by rw [eraseKeys_subtreeAtPosGen, subtreeAtPosGen_posOfKey]; exact hg_val⟩
      have hexec1 :
          SplayDeque.Direct.execRightRotOp (SplayDeque.Direct.eraseKeys B) (.cascade pos gaps) =
            SplayDeque.Direct.eraseKeys (execRightCascadeBatch B pairs) := by
        have hmem_S : ∀ p ∈ pairs, p.2 ∈ S := by
          intro p hp
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          obtain ⟨hlt_i, hpi⟩ := hpairs_S ⟨i, by omega⟩
          rw [List.getElem?_eq_getElem hi] at hpi
          rw [Option.some.inj hpi]
          exact mem_of_mem_leftSpine_gen S (List.getElem_mem hlt_i)
        have hbatch_pos : execRightCascadeBatch B pairs =
            SplayDeque.Direct.applyAtPosGen
              (fun s => SplayDeque.Direct.execGappedCascadeAtRootGen s gaps) B pos := by
          unfold execRightCascadeBatch
          rw [foldl_rotateRightEdge_posOfKey B hB yTop pairs hmem_S]
          refine applyAtPosGen_congr _ _ pos B ?_
          rw [subtreeAtPosGen_posOfKey]; exact hg_exec
        rw [hbatch_pos, eraseKeys_applyAtPosGen B pos
          (fun s => SplayDeque.Direct.execGappedCascadeAtRootGen s gaps)
          (fun s => SplayDeque.Direct.execGappedCascadeAtRoot s gaps)
          (eraseKeys_execGappedCascadeAtRootGen gaps)]
        rfl
      exact ⟨.cascade pos gaps :: seqRest, ⟨hval1, hexec1.symm ▸ hvRest⟩, by
        simp [SplayDeque.Direct.countGappedCascades, countCascadeBatches, hcRest]⟩

private theorem countCascadeBatches_eq_zero_of_le_two {α : Type} [LinearOrder α] (Δ' : ℕ)
    (B : BinaryTree α) (traj : List (RightCascadeTrajStep α))
    (hB : B.IsBST) (hn : B.num_nodes ≤ 2) (htraj : ValidRightCascadeTraj Δ' 2 B traj) :
    countCascadeBatches traj = 0 := by
  induction traj generalizing B with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | singleRot x y =>
      rcases htraj with ⟨_, _, hrest⟩
      have hB' := Solution.BucketB3PostEscape.Internal57.rotateRightEdge_isBST hB x y
      have hn' : (rotateRightEdge B x y).num_nodes = B.num_nodes := by
        rw [BinaryTree.num_nodes_eq_length_toKeyList,
          Solution.BucketB3PostEscape.Internal57.toKeyList_rotateRightEdge,
          ← BinaryTree.num_nodes_eq_length_toKeyList]
      exact ih _ hB' (by omega) hrest
    | cascadeBatch pairs =>
      rcases htraj with ⟨hcasc, _⟩
      rcases hcasc with ⟨_, _, top, _, idx, hpairs, hgaps⟩
      have hg01 := (hgaps ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).1
      obtain ⟨hj1, _⟩ := hpairs ⟨1, by omega⟩
      have hlen_sp := leftSpine_length_le_num_nodes_gen (subtreeAtKey B top)
      have hsub_le : (subtreeAtKey B top).num_nodes ≤ B.num_nodes := by
        clear * -
        induction B with
        | nil => simp [subtreeAtKey]
        | node _ l r ihl ihr =>
          simp only [subtreeAtKey]
          split_ifs
          · simp only [BinaryTree.num_nodes]; omega
          · simp only [BinaryTree.num_nodes]; omega
          · exact le_rfl
      omega

private theorem gapped_right_cascade_bound_sharp
    (i Δ' N : ℕ) (init0 : _root_.BinaryTree Unit) (seq0 : List SplayDeque.Direct.RightRotOp)
    (hi : 2 ≤ i) (hN_pos : 1 ≤ N) (hN_ack : N ≤ ackermann i 1)
    (hinit0_nodes : init0.num_nodes = N)
    (hvalid0 : SplayDeque.Direct.ValidRightRotSeq Δ' (2 * i) init0 seq0) :
    SplayDeque.Direct.countGappedCascades seq0 ≤ 6 * (Δ' + 3) * N := by
  open SplayDeque.Direct in
  let D := Δ' + 2
  have hD_def : D = Δ' + 2 := rfl

  have h_seq_cat :
      ∀ (k : ℕ) (s1 s2 : List RightRotOp) (t : _root_.BinaryTree Unit),
        (ValidRightRotSeq Δ' k t (s1 ++ s2) ↔
          ValidRightRotSeq Δ' k t s1 ∧ ValidRightRotSeq Δ' k (execRightRotSeq t s1) s2) ∧
        execRightRotSeq t (s1 ++ s2) = execRightRotSeq (execRightRotSeq t s1) s2 ∧
        countGappedCascades (s1 ++ s2) = countGappedCascades s1 + countGappedCascades s2 := by
    intro k s1
    induction s1 with
    | nil => intro s2 t; simp [ValidRightRotSeq, execRightRotSeq, countGappedCascades]
    | cons op rest ih =>
      intro s2 t
      obtain ⟨h_val, h_exec, h_cnt⟩ := ih s2 (execRightRotOp t op)
      refine ⟨by simp only [List.cons_append, ValidRightRotSeq, execRightRotSeq, h_val, and_assoc],
        h_exec, by cases op <;> simp only [List.cons_append, countGappedCascades, h_cnt,
          Nat.add_assoc]⟩

  have h_ek_op : ∀ (t : _root_.BinaryTree ℕ) (op : RightRotOp),
      eraseKeys (execRightRotOpGen t op) = execRightRotOp (eraseKeys t) op := by
    intro t op
    cases op with
    | single pos =>
      exact eraseKeys_applyAtPosGen t pos _ _ eraseKeys_rotateRight
    | cascade pos gaps =>
      exact eraseKeys_applyAtPosGen t pos _ _ (eraseKeys_execGappedCascadeAtRootGen gaps)

  have h_labelRange_spec : ∀ (u : _root_.BinaryTree Unit) (a : ℕ),
      IsRangeBST a (labelRange a u) ∧
      (labelRange a u).num_nodes = u.num_nodes ∧
      eraseKeys (labelRange a u) = u := by
    intro u
    induction u with
    | nil => intro _; exact ⟨trivial, rfl, rfl⟩
    | node _ l r ihl ihr =>
      intro a
      obtain ⟨hb_l, hn_l, he_l⟩ := ihl a
      obtain ⟨hb_r, hn_r, he_r⟩ := ihr (a + l.num_nodes + 1)
      exact ⟨⟨by simp only [hn_l], hb_l, hb_r⟩,
        by simp only [labelRange, _root_.BinaryTree.num_nodes, hn_l, hn_r],
        by simp only [labelRange, eraseKeys, he_l, he_r]⟩

  -- Quadratic base potential `sumRightDepth` (same as Φ_ld complementary bound `≤ n²/2`).
  let sumRightDepth : _root_.BinaryTree Unit → ℕ :=
    fun t => _root_.BinaryTree.rec 0 (fun _ _ r sl sr => sl + sr + r.num_nodes) t

  have h_srd_quad : ∀ t : _root_.BinaryTree Unit, 2 * sumRightDepth t ≤ t.num_nodes * t.num_nodes := by
    intro t
    induction t with
    | nil => simp [sumRightDepth, _root_.BinaryTree.num_nodes]
    | node _ l r ihl ihr =>
      change 2 * (sumRightDepth l + sumRightDepth r + r.num_nodes) ≤
        (1 + l.num_nodes + r.num_nodes) * (1 + l.num_nodes + r.num_nodes)
      nlinarith

  have h_rotR_srd : ∀ s : _root_.BinaryTree Unit, 2 ≤ leftSpineLen s →
      s ≠ .nil ∧ s.rotateRight.num_nodes = s.num_nodes ∧
      sumRightDepth s + 1 ≤ sumRightDepth s.rotateRight := by
    rintro (_ | ⟨_, _ | ⟨_, a, b⟩, c⟩) h
    · simp [leftSpineLen] at h
    · simp [leftSpineLen] at h
    · refine ⟨by simp, by simp [_root_.BinaryTree.rotateRight, _root_.BinaryTree.num_nodes]; omega, ?_⟩
      change (sumRightDepth a + sumRightDepth b + b.num_nodes) + sumRightDepth c + c.num_nodes + 1 ≤
        sumRightDepth a + (sumRightDepth b + sumRightDepth c + c.num_nodes) +
          (1 + b.num_nodes + c.num_nodes)
      omega

  have h_applyLD_srd :
      ∀ (d δ : ℕ) (f : _root_.BinaryTree Unit → _root_.BinaryTree Unit) (t : _root_.BinaryTree Unit),
        subtreeAtLeftDepth t d ≠ .nil →
        (f (subtreeAtLeftDepth t d)).num_nodes = (subtreeAtLeftDepth t d).num_nodes →
        sumRightDepth (subtreeAtLeftDepth t d) + δ ≤ sumRightDepth (f (subtreeAtLeftDepth t d)) →
        (applyAtLeftDepth f t d).num_nodes = t.num_nodes ∧
        sumRightDepth t + δ ≤ sumRightDepth (applyAtLeftDepth f t d) := by
    intro d
    induction d with
    | zero => intro _ _ t _ hfn hfs; cases t <;> exact ⟨hfn, hfs⟩
    | succ d ih =>
      intro δ f t hne hfn hfs
      rcases t with _ | ⟨_, l, r⟩
      · exact absurd rfl hne
      · obtain ⟨hn_l, hs_l⟩ := ih δ f l hne hfn hfs
        refine ⟨by simp [applyAtLeftDepth, _root_.BinaryTree.num_nodes, hn_l], ?_⟩
        change (sumRightDepth l + sumRightDepth r + r.num_nodes) + δ ≤
          sumRightDepth (applyAtLeftDepth f l d) + sumRightDepth r + r.num_nodes
        omega

  have h_cascRoot_srd :
      ∀ (gaps : List ℕ) (s : _root_.BinaryTree Unit),
        validGappedCascadeAtRoot Δ' s gaps →
        s ≠ .nil ∧ (execGappedCascadeAtRoot s gaps).num_nodes = s.num_nodes ∧
        sumRightDepth s + (gaps.length + 1) ≤ sumRightDepth (execGappedCascadeAtRoot s gaps) := by
    intro gaps
    induction gaps with
    | nil => intro s hv; exact h_rotR_srd s hv
    | cons g rest ih =>
      rintro (_ | ⟨_, _ | ⟨_, a, b⟩, c⟩) hv
      · exact False.elim hv
      · exact False.elim hv
      · obtain ⟨hne_sub, hn_sub, hs_sub⟩ := ih (subtreeAtLeftDepth a g) hv.2
        obtain ⟨hn_a, hs_a⟩ := h_applyLD_srd g (rest.length + 1)
          (fun x => execGappedCascadeAtRoot x rest) a hne_sub hn_sub hs_sub
        refine ⟨by simp, by simp [execGappedCascadeAtRoot, _root_.BinaryTree.num_nodes, hn_a]; omega,
          ?_⟩
        change (sumRightDepth a + sumRightDepth b + b.num_nodes) + sumRightDepth c +
            c.num_nodes + (rest.length + 1 + 1) ≤
          sumRightDepth (applyAtLeftDepth (fun x => execGappedCascadeAtRoot x rest) a g) +
            (sumRightDepth b + sumRightDepth c + c.num_nodes) + (1 + b.num_nodes + c.num_nodes)
        omega

  have h_applyPos_srd :
      ∀ (pos : List Dir) (δ : ℕ) (f : _root_.BinaryTree Unit → _root_.BinaryTree Unit)
        (t : _root_.BinaryTree Unit),
        subtreeAtPos t pos ≠ .nil →
        (f (subtreeAtPos t pos)).num_nodes = (subtreeAtPos t pos).num_nodes →
        sumRightDepth (subtreeAtPos t pos) + δ ≤ sumRightDepth (f (subtreeAtPos t pos)) →
        (applyAtPos f t pos).num_nodes = t.num_nodes ∧
        sumRightDepth t + δ ≤ sumRightDepth (applyAtPos f t pos) := by
    intro pos
    induction pos with
    | nil => intro _ _ t _ hfn hfs; cases t <;> exact ⟨hfn, hfs⟩
    | cons dir rest ih =>
      intro δ f t hne hfn hfs
      rcases t with _ | ⟨_, l, r⟩
      · cases dir <;> exact absurd rfl hne
      · cases dir with
        | L =>
          obtain ⟨hn_l, hs_l⟩ := ih δ f l hne hfn hfs
          refine ⟨by simp [applyAtPos, _root_.BinaryTree.num_nodes, hn_l], ?_⟩
          change (sumRightDepth l + sumRightDepth r + r.num_nodes) + δ ≤
            sumRightDepth (applyAtPos f l rest) + sumRightDepth r + r.num_nodes
          omega
        | R =>
          obtain ⟨hn_r, hs_r⟩ := ih δ f r hne hfn hfs
          refine ⟨by simp [applyAtPos, _root_.BinaryTree.num_nodes, hn_r], ?_⟩
          change (sumRightDepth l + sumRightDepth r + r.num_nodes) + δ ≤
            sumRightDepth l + sumRightDepth (applyAtPos f r rest) +
              (applyAtPos f r rest).num_nodes
          omega

  have h_quad_base :
      ∀ (k : ℕ) (u : _root_.BinaryTree Unit) (seq : List RightRotOp),
        ValidRightRotSeq Δ' k u seq →
        2 * k * countGappedCascades seq ≤ u.num_nodes * u.num_nodes := by
    intro k
    have h_aux : ∀ (seq : List RightRotOp) (u : _root_.BinaryTree Unit),
        ValidRightRotSeq Δ' k u seq →
        (execRightRotSeq u seq).num_nodes = u.num_nodes ∧
        sumRightDepth u + k * countGappedCascades seq ≤ sumRightDepth (execRightRotSeq u seq) := by
      intro seq
      induction seq with
      | nil => intro u _; simp [execRightRotSeq, countGappedCascades]
      | cons op rest ih =>
        intro u ⟨hop, hrest⟩
        cases op with
        | single pos =>
          obtain ⟨hne, hfn, hfs⟩ := h_rotR_srd (subtreeAtPos u pos) hop
          obtain ⟨hn_op, hs_op⟩ := h_applyPos_srd pos 1 _root_.BinaryTree.rotateRight u hne hfn hfs
          obtain ⟨hn_rest, hs_rest⟩ := ih _ hrest
          exact ⟨by simp only [execRightRotSeq]; rw [hn_rest]; exact hn_op, by
            simp only [countGappedCascades, execRightRotSeq, execRightRotOp] at hs_rest ⊢; omega⟩
        | cascade pos gaps =>
          obtain ⟨hk_eq, hv_casc⟩ := hop
          obtain ⟨hne, hfn, hfs⟩ := h_cascRoot_srd gaps (subtreeAtPos u pos) hv_casc
          rw [hk_eq] at hfs
          obtain ⟨hn_op, hs_op⟩ := h_applyPos_srd pos k
            (fun x => execGappedCascadeAtRoot x gaps) u hne hfn hfs
          obtain ⟨hn_rest, hs_rest⟩ := ih _ hrest
          refine ⟨by simp only [execRightRotSeq]; rw [hn_rest]; exact hn_op, ?_⟩
          simp only [countGappedCascades, execRightRotSeq, execRightRotOp] at hs_rest ⊢
          nlinarith
    intro u seq hv
    obtain ⟨hn_end, hs_end⟩ := h_aux seq u hv
    have hq := h_srd_quad (execRightRotSeq u seq)
    rw [hn_end] at hq
    nlinarith

  -- Right-spine stacking for Step 4 (`q = ⌊M_lg / N_sm⌋` copies).
  let appendRightmost : _root_.BinaryTree Unit → _root_.BinaryTree Unit → _root_.BinaryTree Unit :=
    fun u tail => _root_.BinaryTree.rec tail (fun u0 l _ _ r_res => .node u0 l r_res) u

  have h_appR_nodes : ∀ u tail : _root_.BinaryTree Unit,
      (appendRightmost u tail).num_nodes = u.num_nodes + tail.num_nodes := by
    intro u tail
    induction u with
    | nil => simp [appendRightmost, _root_.BinaryTree.num_nodes]
    | node _ l r _ ihr =>
      change 1 + l.num_nodes + (appendRightmost r tail).num_nodes =
        (1 + l.num_nodes + r.num_nodes) + tail.num_nodes; omega

  have h_appR_op :
      ∀ (k : ℕ) (tail : _root_.BinaryTree Unit) (op : RightRotOp) (u : _root_.BinaryTree Unit),
        validRightRotOp Δ' k u op →
        validRightRotOp Δ' k (appendRightmost u tail) op ∧
        execRightRotOp (appendRightmost u tail) op = appendRightmost (execRightRotOp u op) tail := by
    intro k tail op
    cases op with
    | single pos =>
      induction pos with
      | nil =>
        rintro (_ | ⟨_, _ | ⟨_, _, _⟩, _⟩) hv
        · simp [validRightRotOp, subtreeAtPos, leftSpineLen] at hv
        · simp [validRightRotOp, subtreeAtPos, leftSpineLen] at hv
        · exact ⟨hv, rfl⟩
      | cons dir rest ih =>
        rintro (_ | ⟨u0, l, r⟩) hv
        · cases dir <;> simp [validRightRotOp, subtreeAtPos, leftSpineLen] at hv
        · cases dir with
          | L => exact ⟨hv, rfl⟩
          | R => obtain ⟨h1, h2⟩ := ih r hv; exact ⟨h1, congrArg (_root_.BinaryTree.node u0 l) h2⟩
    | cascade pos gaps =>
      induction pos with
      | nil =>
        rintro (_ | ⟨_, _ | ⟨_, _, _⟩, _⟩) ⟨hk_eq, hv_casc⟩
        · cases gaps <;> simp [subtreeAtPos, validGappedCascadeAtRoot, leftSpineLen] at hv_casc
        · cases gaps <;> simp [subtreeAtPos, validGappedCascadeAtRoot, leftSpineLen] at hv_casc
        · cases gaps <;> exact ⟨⟨hk_eq, hv_casc⟩, rfl⟩
      | cons dir rest ih =>
        rintro (_ | ⟨u0, l, r⟩) hv
        · obtain ⟨_, hv_casc⟩ := hv
          cases dir <;> cases gaps <;>
            simp [subtreeAtPos, validGappedCascadeAtRoot, leftSpineLen] at hv_casc
        · cases dir with
          | L => exact ⟨hv, rfl⟩
          | R => obtain ⟨h1, h2⟩ := ih r hv; exact ⟨h1, congrArg (_root_.BinaryTree.node u0 l) h2⟩

  have h_appR_seq :
      ∀ (k : ℕ) (tail : _root_.BinaryTree Unit) (u_seq : List RightRotOp)
        (u : _root_.BinaryTree Unit),
        ValidRightRotSeq Δ' k u u_seq →
        ValidRightRotSeq Δ' k (appendRightmost u tail) u_seq ∧
        execRightRotSeq (appendRightmost u tail) u_seq =
          appendRightmost (execRightRotSeq u u_seq) tail := by
    intro k tail u_seq
    induction u_seq with
    | nil => intro _ _; exact ⟨trivial, rfl⟩
    | cons op rest ih =>
      intro u ⟨hop, hrest⟩
      obtain ⟨hop', hex_op⟩ := h_appR_op k tail op u hop
      obtain ⟨hrest', hex_rest⟩ := ih (execRightRotOp u op) hrest
      exact ⟨⟨hop', hex_op ▸ hrest'⟩, by simp only [execRightRotSeq, hex_op, hex_rest]⟩

  let shiftOp : List Dir → RightRotOp → RightRotOp := fun pref op =>
    match op with
    | .single pos => .single (pref ++ pos)
    | .cascade pos gaps => .cascade (pref ++ pos) gaps

  have h_shiftR_pos :
      ∀ (w tail : _root_.BinaryTree Unit) (pos : List Dir)
        (f : _root_.BinaryTree Unit → _root_.BinaryTree Unit),
        subtreeAtPos (appendRightmost w tail) (List.replicate (rightSpineLen w) Dir.R ++ pos) =
          subtreeAtPos tail pos ∧
        applyAtPos f (appendRightmost w tail) (List.replicate (rightSpineLen w) Dir.R ++ pos) =
          appendRightmost w (applyAtPos f tail pos) := by
    intro w tail pos f
    induction w with
    | nil => exact ⟨rfl, rfl⟩
    | node u0 l r _ ihr =>
      have hrep : List.replicate (rightSpineLen (.node u0 l r)) Dir.R =
          Dir.R :: List.replicate (rightSpineLen r) Dir.R := by
        simp only [rightSpineLen, Nat.add_comm 1]; rfl
      rw [hrep, List.cons_append]
      exact ⟨ihr.1, congrArg (_root_.BinaryTree.node u0 l) ihr.2⟩

  have h_shiftR_seq :
      ∀ (k : ℕ) (w : _root_.BinaryTree Unit) (tail_seq : List RightRotOp)
        (tail : _root_.BinaryTree Unit),
        ValidRightRotSeq Δ' k tail tail_seq →
        ValidRightRotSeq Δ' k (appendRightmost w tail)
          (tail_seq.map (shiftOp (List.replicate (rightSpineLen w) Dir.R))) ∧
        countGappedCascades (tail_seq.map (shiftOp (List.replicate (rightSpineLen w) Dir.R))) =
          countGappedCascades tail_seq := by
    intro k w tail_seq
    induction tail_seq with
    | nil => intro _ _; exact ⟨trivial, rfl⟩
    | cons op rest ih =>
      intro tail ⟨hop, hrest⟩
      obtain ⟨hrest_v, hrest_c⟩ := ih (execRightRotOp tail op) hrest
      cases op with
      | single pos =>
        obtain ⟨hsub, happ⟩ := h_shiftR_pos w tail pos _root_.BinaryTree.rotateRight
        exact ⟨⟨by simp only [shiftOp, validRightRotOp, hsub]; exact hop,
          by simp only [shiftOp, execRightRotOp, happ]; exact hrest_v⟩, hrest_c⟩
      | cascade pos gaps =>
        obtain ⟨hsub, happ⟩ := h_shiftR_pos w tail pos (fun s => execGappedCascadeAtRoot s gaps)
        exact ⟨⟨by simp only [shiftOp, validRightRotOp, hsub]; exact hop,
          by simp only [shiftOp, execRightRotOp, happ]; exact hrest_v⟩,
          by simp only [List.map_cons, shiftOp, countGappedCascades, hrest_c]⟩

  have h_superadd_pad :
      ∀ (k C N_sm M_lg : ℕ), 1 ≤ N_sm → N_sm ≤ M_lg →
        (∀ (v : _root_.BinaryTree Unit) (v_seq : List RightRotOp),
          v.num_nodes = M_lg → ValidRightRotSeq Δ' k v v_seq →
          countGappedCascades v_seq ≤ C * M_lg) →
        ∀ (u : _root_.BinaryTree Unit) (u_seq : List RightRotOp),
          u.num_nodes = N_sm → ValidRightRotSeq Δ' k u u_seq →
          countGappedCascades u_seq ≤ 2 * C * N_sm := by
    intro k C N_sm M_lg hN_sm hNM hM_bound u u_seq hu_nodes hu_val
    let chainTree : ℕ → _root_.BinaryTree Unit :=
      fun m => Nat.rec .nil (fun _ acc => .node () .nil acc) m
    have h_chain_nodes : ∀ m : ℕ, (chainTree m).num_nodes = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => change 1 + 0 + (chainTree m).num_nodes = m + 1; omega
    have h_stack : ∀ d : ℕ, ∃ (vd : _root_.BinaryTree Unit) (seq_d : List RightRotOp),
        vd.num_nodes = d * N_sm + M_lg % N_sm ∧
        ValidRightRotSeq Δ' k vd seq_d ∧
        countGappedCascades seq_d = d * countGappedCascades u_seq := by
      intro d
      induction d with
      | zero => exact ⟨chainTree (M_lg % N_sm), [], by simp [h_chain_nodes], trivial, by simp [countGappedCascades]⟩
      | succ d ih =>
        obtain ⟨vd, seq_d, hvd_n, hvd_v, hvd_c⟩ := ih
        let u_end := execRightRotSeq u u_seq
        let seq_shift := seq_d.map (shiftOp (List.replicate (rightSpineLen u_end) Dir.R))
        obtain ⟨hu_v', hu_ex'⟩ := h_appR_seq k vd u_seq u hu_val
        obtain ⟨hs_v, hs_c⟩ := h_shiftR_seq k u_end seq_d vd hvd_v
        obtain ⟨hcat_v, _, hcat_c⟩ := h_seq_cat k u_seq seq_shift (appendRightmost u vd)
        refine ⟨appendRightmost u vd, u_seq ++ seq_shift,
          by rw [h_appR_nodes, hu_nodes, hvd_n]; ring,
          by rw [hcat_v, hu_ex']; exact ⟨hu_v', hs_v⟩,
          by rw [hcat_c, hs_c, hvd_c]; ring⟩
    let d := M_lg / N_sm
    have hd_pos : 0 < d := Nat.div_pos hNM hN_sm
    obtain ⟨v, v_seq, hv_n, hv_v, hv_c⟩ := h_stack d
    have hdiv := Nat.div_add_mod M_lg N_sm
    have hmod_lt := Nat.mod_lt M_lg hN_sm
    have hv_M : v.num_nodes = M_lg := by rw [hv_n]; dsimp only [d]; nlinarith
    have h_v_le := hM_bound v v_seq hv_M hv_v
    have hM_le : M_lg ≤ 2 * d * N_sm := by dsimp only [d]; nlinarith
    have h_mul_le : d * countGappedCascades u_seq ≤ d * (2 * C * N_sm) := by
      calc d * countGappedCascades u_seq
        _ = countGappedCascades v_seq := hv_c.symm
        _ ≤ C * M_lg := h_v_le
        _ ≤ C * (2 * d * N_sm) := Nat.mul_le_mul_left C hM_le
        _ = d * (2 * C * N_sm) := by ring
    exact Nat.le_of_mul_le_mul_left h_mul_le hd_pos

  -- Tamari simulation on `BinaryTree Unit` (from `rightReachList 0` dominance).
  have h_rr_len : ∀ (t : _root_.BinaryTree Unit) (a : ℕ), (rightReachList a t).length = t.num_nodes := by
    intro t; induction t with
    | nil => intro _; rfl
    | node _ l r ihl ihr =>
      intro a; simp only [rightReachList, List.length_append, List.length_singleton, ihl, ihr,
        _root_.BinaryTree.num_nodes]; omega

  have h_rr_shift : ∀ (t : _root_.BinaryTree Unit) (a b : ℕ),
      rightReachList (a + b) t = (rightReachList a t).map (· + b) := by
    intro t; induction t with
    | nil => intro _ _; rfl
    | node _ l r ihl ihr =>
      intro a b; simp only [rightReachList, List.map_append, List.map_cons, List.map_nil]
      rw [ihl a b,
        show a + b + l.num_nodes + r.num_nodes = a + l.num_nodes + r.num_nodes + b by omega,
        show a + b + l.num_nodes + 1 = (a + l.num_nodes + 1) + b by omega,
        ihr (a + l.num_nodes + 1) b]

  have h_rr_lt : ∀ (t : _root_.BinaryTree Unit) (a x : ℕ),
      x ∈ rightReachList a t → x < a + t.num_nodes := by
    intro t; induction t with
    | nil => intro _ _ hx; simp [rightReachList] at hx
    | node _ l r ihl ihr =>
      intro a x hx
      simp only [rightReachList, List.mem_append, List.mem_singleton] at hx
      simp only [_root_.BinaryTree.num_nodes]
      rcases hx with (h | h) | h
      · have := ihl a x h; omega
      · omega
      · have := ihr (a + l.num_nodes + 1) x h; omega

  have h_forall2_take : ∀ (xs ys : List ℕ), List.Forall₂ (· ≤ ·) xs ys →
      ∀ d : ℕ, List.Forall₂ (· ≤ ·) (xs.take d) (ys.take d) := by
    intro xs ys h; induction h with
    | nil => intro _; simp
    | cons hxy _ ih => intro d; cases d with | zero => simp | succ d => exact .cons hxy (ih d)

  have h_forall2_drop : ∀ (xs ys : List ℕ), List.Forall₂ (· ≤ ·) xs ys →
      ∀ d : ℕ, List.Forall₂ (· ≤ ·) (xs.drop d) (ys.drop d) := by
    intro xs ys h; induction h with
    | nil => intro _; simp
    | cons hxy hr ih => intro d; cases d with | zero => exact .cons hxy hr | succ d => exact ih d

  have h_forall2_ub : ∀ (xs ys : List ℕ) (B : ℕ), List.Forall₂ (· ≤ ·) xs ys →
      (∀ y ∈ ys, y < B) → ∀ x ∈ xs, x < B := by
    intro xs ys B h; induction h with
    | nil => intro _ _ hx; simp at hx
    | cons hxy _ ih =>
      intro hy x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · have := hy _ List.mem_cons_self; omega
      · exact ih (fun y hm => hy y (List.mem_cons_of_mem _ hm)) x hx'

  have h_forall2_unmap_add : ∀ (xs ys : List ℕ) (b : ℕ),
      List.Forall₂ (· ≤ ·) (xs.map (· + b)) (ys.map (· + b)) → List.Forall₂ (· ≤ ·) xs ys := by
    intro xs; induction xs with
    | nil => intro ys _ h; cases ys <;> simp_all
    | cons x xs ih =>
      intro ys b h; cases ys with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons, List.forall₂_cons] at h
        exact .cons (by omega) (ih ys b h.2)

  have h_mapDir_seq : ∀ (k : ℕ) (dir : Dir) (sub_seq : List RightRotOp),
      countGappedCascades sub_seq = 0 →
      countGappedCascades (sub_seq.map (shiftOp [dir])) = 0 ∧
      (∀ l r : _root_.BinaryTree Unit, dir = .L → ValidRightRotSeq Δ' k l sub_seq →
        ValidRightRotSeq Δ' k (.node () l r) (sub_seq.map (shiftOp [.L])) ∧
        execRightRotSeq (.node () l r) (sub_seq.map (shiftOp [.L])) =
          .node () (execRightRotSeq l sub_seq) r) ∧
      (∀ l r : _root_.BinaryTree Unit, dir = .R → ValidRightRotSeq Δ' k r sub_seq →
        ValidRightRotSeq Δ' k (.node () l r) (sub_seq.map (shiftOp [.R])) ∧
        execRightRotSeq (.node () l r) (sub_seq.map (shiftOp [.R])) =
          .node () l (execRightRotSeq r sub_seq)) := by
    intro k dir sub_seq; induction sub_seq with
    | nil => intro _; exact ⟨rfl, fun _ _ _ _ => ⟨trivial, rfl⟩, fun _ _ _ _ => ⟨trivial, rfl⟩⟩
    | cons op rest ih =>
      intro hc0; cases op with
      | cascade _ _ => simp [countGappedCascades] at hc0
      | single pos =>
        obtain ⟨hc, hL, hR⟩ := ih hc0
        exact ⟨hc,
          fun l r hd ⟨hop, hr⟩ => let ⟨hv, he⟩ := hL _ r hd hr; ⟨⟨hop, hv⟩, he⟩,
          fun l r hd ⟨hop, hr⟩ => let ⟨hv, he⟩ := hR l _ hd hr; ⟨⟨hop, hv⟩, he⟩⟩

  have h_tamari_sim :
      ∀ (k : ℕ) (t1 t2 : _root_.BinaryTree Unit),
        t1.num_nodes = t2.num_nodes →
        List.Forall₂ (· ≤ ·) (rightReachList 0 t1) (rightReachList 0 t2) →
        ∃ seq : List RightRotOp,
          ValidRightRotSeq Δ' k t1 seq ∧ execRightRotSeq t1 seq = t2 ∧
          countGappedCascades seq = 0 := by
    intro k
    have h_lift_root :
        ∀ (n : ℕ) (t : _root_.BinaryTree Unit) (m2 : ℕ),
          t.num_nodes = n → m2 < n →
          (∀ x ∈ (rightReachList 0 t).take m2, x < m2) →
          ∃ (l' r' : _root_.BinaryTree Unit) (up_ops : List RightRotOp),
            ValidRightRotSeq Δ' k t up_ops ∧
            execRightRotSeq t up_ops = .node () l' r' ∧
            countGappedCascades up_ops = 0 ∧
            l'.num_nodes = m2 ∧
            (_root_.BinaryTree.node () l' r').num_nodes = n ∧
            rightReachList 0 l' = (rightReachList 0 t).take m2 ∧
            rightReachList (m2 + 1) r' = (rightReachList 0 t).drop (m2 + 1) := by
      intro n; induction n using Nat.strong_induction_on with
      | h n ih =>
        intro t m2 htn hm2_lt h_ub
        rcases t with _ | ⟨_, l, r⟩
        · simp [_root_.BinaryTree.num_nodes] at htn; omega
        · simp only [_root_.BinaryTree.num_nodes] at htn
          have hlen_l := h_rr_len l 0
          have h_not_lt : ¬ l.num_nodes < m2 := by
            intro hlt
            have hmem : 0 + l.num_nodes + r.num_nodes ∈ (rightReachList 0 (.node () l r)).take m2 := by
              rw [List.mem_iff_getElem]
              refine ⟨l.num_nodes, by rw [List.length_take, h_rr_len]; simp [_root_.BinaryTree.num_nodes]; omega, ?_⟩
              simp [rightReachList, hlen_l]
            have := h_ub _ hmem; omega
          by_cases hm_eq : l.num_nodes = m2
          · subst hm_eq
            refine ⟨l, r, [], trivial, rfl, rfl, rfl, by simp [_root_.BinaryTree.num_nodes]; omega, ?_, ?_⟩
            · simp only [rightReachList, List.append_assoc]
              rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            · simp only [rightReachList, List.append_assoc, List.singleton_append, Nat.zero_add]
              rw [List.drop_append, hlen_l]
              simp only [Nat.add_sub_cancel_left, List.drop_succ_cons, List.drop_zero,
                List.drop_eq_nil_of_le (show (rightReachList 0 l).length ≤ l.num_nodes + 1 by omega),
                List.nil_append]
          · have h_take_t : (rightReachList 0 (.node () l r)).take m2 = (rightReachList 0 l).take m2 := by
              simp only [rightReachList, List.append_assoc]
              exact List.take_append_of_le_length (by omega)
            obtain ⟨A, B, l_ops, hl_val, hl_ex, hl_cnt, hA_n, hAB_n, hA_rr, hB_rr⟩ :=
              ih l.num_nodes (by omega) l m2 rfl (by omega) (h_take_t ▸ h_ub)
            obtain ⟨hc_map, hL_map, _⟩ := h_mapDir_seq k .L l_ops hl_cnt
            obtain ⟨hmid_val, hmid_ex⟩ := hL_map l r rfl hl_val
            rw [hl_ex] at hmid_ex
            have hrot_val : ValidRightRotSeq Δ' k (.node () (.node () A B) r) [.single []] :=
              ⟨by simp [validRightRotOp, subtreeAtPos, leftSpineLen]; omega, trivial⟩
            obtain ⟨hcat_v, hcat_ex, hcat_c⟩ :=
              h_seq_cat k (l_ops.map (shiftOp [.L])) [.single []] (.node () l r)
            refine ⟨A, .node () B r, l_ops.map (shiftOp [.L]) ++ [.single []],
              by rw [hcat_v, hmid_ex]; exact ⟨hmid_val, hrot_val⟩,
              by rw [hcat_ex, hmid_ex]; rfl,
              by rw [hcat_c, hc_map]; rfl, hA_n,
              by simp only [_root_.BinaryTree.num_nodes] at hAB_n ⊢; omega,
              by rw [hA_rr, h_take_t], ?_⟩
            simp only [rightReachList, List.append_assoc, Nat.zero_add] at hB_rr ⊢
            simp only [_root_.BinaryTree.num_nodes] at hAB_n
            rw [List.drop_append_of_le_length (by omega), hB_rr,
              show m2 + 1 + B.num_nodes = l.num_nodes by omega]
    have h_ind : ∀ (n : ℕ) (t1 t2 : _root_.BinaryTree Unit),
        t2.num_nodes = n → t1.num_nodes = n →
        List.Forall₂ (· ≤ ·) (rightReachList 0 t1) (rightReachList 0 t2) →
        ∃ seq : List RightRotOp,
          ValidRightRotSeq Δ' k t1 seq ∧ execRightRotSeq t1 seq = t2 ∧
          countGappedCascades seq = 0 := by
      intro n; induction n using Nat.strong_induction_on with
      | h n ih =>
        intro t1 t2 ht2n ht1n hfor
        rcases t2 with _ | ⟨_, l2, r2⟩
        · cases t1 with
          | nil => exact ⟨[], trivial, rfl, rfl⟩
          | node _ _ _ => simp [_root_.BinaryTree.num_nodes] at ht2n ht1n; omega
        · simp only [_root_.BinaryTree.num_nodes] at ht2n
          let m2 := l2.num_nodes
          have hlen_l2 := h_rr_len l2 0
          have h_t2_take : (rightReachList 0 (.node () l2 r2)).take m2 = rightReachList 0 l2 := by
            simp only [rightReachList, List.append_assoc]
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have h_t2_drop : (rightReachList 0 (.node () l2 r2)).drop (m2 + 1) =
              rightReachList (m2 + 1) r2 := by
            simp only [rightReachList, List.append_assoc, List.singleton_append, Nat.zero_add]
            rw [List.drop_append, hlen_l2]
            simp only [m2, Nat.add_sub_cancel_left, List.drop_succ_cons, List.drop_zero,
              List.drop_eq_nil_of_le (show (rightReachList 0 l2).length ≤ l2.num_nodes + 1 by omega),
              List.nil_append]
          have hfor_take := h_forall2_take _ _ hfor m2
          rw [h_t2_take] at hfor_take
          have hub_t1 : ∀ x ∈ (rightReachList 0 t1).take m2, x < m2 :=
            h_forall2_ub _ _ m2 hfor_take (fun y hy => by have := h_rr_lt l2 0 y hy; omega)
          obtain ⟨l1', r1', up_ops, hup_v, hup_ex, hup_c, hl1_n, ht1'_n, hl1_rr, hr1_rr⟩ :=
            h_lift_root n t1 m2 ht1n (by omega) hub_t1
          have hfor_drop := h_forall2_drop _ _ hfor (m2 + 1)
          rw [← hr1_rr, h_t2_drop] at hfor_drop
          have hfor_r : List.Forall₂ (· ≤ ·) (rightReachList 0 r1') (rightReachList 0 r2) := by
            have hs1 := h_rr_shift r1' 0 (m2 + 1)
            have hs2 := h_rr_shift r2 0 (m2 + 1)
            simp only [Nat.zero_add] at hs1 hs2
            rw [hs1, hs2] at hfor_drop
            exact h_forall2_unmap_add _ _ (m2 + 1) hfor_drop
          obtain ⟨seq_L, hsL_v, hsL_ex, hsL_c⟩ :=
            ih m2 (by omega) l1' l2 rfl hl1_n (hl1_rr.symm ▸ hfor_take)
          obtain ⟨seq_R, hsR_v, hsR_ex, hsR_c⟩ :=
            ih r2.num_nodes (by omega) r1' r2 rfl
              (by simp [_root_.BinaryTree.num_nodes] at ht1'_n; omega) hfor_r
          obtain ⟨hc_L, hmap_L, _⟩ := h_mapDir_seq k .L seq_L hsL_c
          obtain ⟨hc_R, _, hmap_R⟩ := h_mapDir_seq k .R seq_R hsR_c
          obtain ⟨hLv, hLex⟩ := hmap_L l1' r1' rfl hsL_v
          rw [hsL_ex] at hLex
          obtain ⟨hRv, hRex⟩ := hmap_R l2 r1' rfl hsR_v
          rw [hsR_ex] at hRex
          obtain ⟨hc1_v, hc1_ex, hc1_c⟩ := h_seq_cat k up_ops (seq_L.map (shiftOp [.L])) t1
          obtain ⟨hc2_v, hc2_ex, hc2_c⟩ :=
            h_seq_cat k (up_ops ++ seq_L.map (shiftOp [.L])) (seq_R.map (shiftOp [.R])) t1
          exact ⟨(up_ops ++ seq_L.map (shiftOp [.L])) ++ seq_R.map (shiftOp [.R]),
            by rw [hc2_v, hc1_v, hc1_ex, hup_ex, hLex]; exact ⟨⟨hup_v, hLv⟩, hRv⟩,
            by rw [hc2_ex, hc1_ex, hup_ex, hLex, hRex],
            by rw [hc2_c, hc1_c, hup_c, hc_L, hc_R]⟩
    intro t1 t2 hn hfor; exact h_ind t2.num_nodes t1 t2 rfl hn hfor

  have h_global_proj_seq :
      ∀ (k' M S : ℕ), 1 ≤ k' → 1 ≤ M → D ≤ S →
        ∀ (seq : List RightRotOp) (T : _root_.BinaryTree ℕ),
          IsRangeBST 0 T → T.num_nodes = M * S →
          ValidRightRotSeq Δ' (k' + 2) (eraseKeys T) seq →
          ∃ g_seq : List RightRotOp,
            ValidRightRotSeq Δ' k' (globalTree D S T) g_seq ∧
            countPureInterblockCascades S T seq = countGappedCascades g_seq := by
    intro k' M S hk' hM hS seq
    induction seq with
    | nil => intro T _ _ _; exact ⟨[], trivial, rfl⟩
    | cons op rest ih =>
      intro T hbst hnodes ⟨hop, hrest⟩
      let T' := execRightRotOpGen T op
      have ⟨hG_n, hdom_step⟩ := preorder_global_single_dominance Δ' M S T hM hS hbst hnodes
      obtain ⟨hbst', hnodes', hreach⟩ := hdom_step (k' + 2) op hop
      have ⟨hG'_n, _⟩ := preorder_global_single_dominance Δ' M S T' hM hS hbst' hnodes'
      rw [← h_ek_op T op] at hrest
      obtain ⟨g_rest, hg_rest_v, hg_rest_c⟩ := ih T' hbst' hnodes' hrest
      cases op with
      | single pos =>
        obtain ⟨step_ops, hst_v, hst_ex, hst_c⟩ :=
          h_tamari_sim k' _ _ (hG_n.trans hG'_n.symm) hreach
        obtain ⟨hcat_v, _, hcat_c⟩ := h_seq_cat k' step_ops g_rest (globalTree D S T)
        exact ⟨step_ops ++ g_rest, by rw [hcat_v, hst_ex]; exact ⟨hst_v, hg_rest_v⟩,
          by simp only [countPureInterblockCascades, hcat_c, hst_c, Nat.zero_add]; exact hg_rest_c⟩
      | cascade pos gaps =>
        cases hp : allPairsInterblock S (subtreeAtPosGen T pos) gaps with
        | false =>
          obtain ⟨step_ops, hst_v, hst_ex, hst_c⟩ :=
            h_tamari_sim k' _ _ (hG_n.trans hG'_n.symm) hreach
          obtain ⟨hcat_v, _, hcat_c⟩ := h_seq_cat k' step_ops g_rest (globalTree D S T)
          exact ⟨step_ops ++ g_rest, by rw [hcat_v, hst_ex]; exact ⟨hst_v, hg_rest_v⟩,
            by simp only [countPureInterblockCascades, hp, Bool.false_eq_true, ↓reduceIte,
              hcat_c, hst_c, Nat.zero_add]; exact hg_rest_c⟩
        | true =>
          obtain ⟨step_ops, hst_v, hst_ex, hst_c⟩ :=
            preorder_global_interblock_cascade_proj Δ' k' M S T pos gaps hk' hM hS hbst hnodes
              hop hp
          obtain ⟨hcat_v, _, hcat_c⟩ := h_seq_cat k' step_ops g_rest (globalTree D S T)
          refine ⟨step_ops ++ g_rest, by rw [hcat_v, hst_ex]; exact ⟨hst_v, hg_rest_v⟩, ?_⟩
          simp only [countPureInterblockCascades, hp, ↓reduceIte, hcat_c, hst_c]
          dsimp only [T'] at hg_rest_c; omega

  have h_step_comb :
      ∀ (k' M S B_blk B_glb : ℕ), 1 ≤ k' → 1 ≤ M → D ≤ S →
        (∀ w w_seq, w.num_nodes = S → ValidRightRotSeq Δ' (k' + 2) w w_seq →
          countGappedCascades w_seq ≤ B_blk) →
        (∀ g g_seq, g.num_nodes = D * M → ValidRightRotSeq Δ' k' g g_seq →
          countGappedCascades g_seq ≤ B_glb) →
        ∀ u seq, u.num_nodes = M * S → ValidRightRotSeq Δ' (k' + 2) u seq →
          countGappedCascades seq ≤ M * B_blk + (D + 1) * (M * S) + B_glb := by
    intro k' M S B_blk B_glb hk' hM hS h_blk h_glb u seq hu_n hv
    obtain ⟨_, b_seqs, hb_spec, hcnt_le⟩ :=
      block_and_typeB_cascade_bound Δ' (k' + 2) M S u seq (by omega) hM (by omega) hu_n hv
    have h_sum_blk : (∑ m : Fin M, countGappedCascades (b_seqs m).2) ≤ M * B_blk := by
      calc (∑ m : Fin M, countGappedCascades (b_seqs m).2)
        _ ≤ (Finset.univ : Finset (Fin M)).card • B_blk :=
            Finset.sum_le_card_nsmul _ _ _ (fun m _ => h_blk _ _ (hb_spec m).1 (hb_spec m).2)
        _ = M * B_blk := by simp [smul_eq_mul]
    let T0 := labelRange 0 u
    obtain ⟨hT0_bst, hT0_n, hT0_ek⟩ := h_labelRange_spec u 0
    rw [hu_n] at hT0_n
    have ⟨hG0_n, _⟩ := preorder_global_single_dominance Δ' M S T0 hM hS hT0_bst hT0_n
    obtain ⟨g_seq, hg_v, hg_c⟩ :=
      h_global_proj_seq k' M S hk' hM hS seq T0 hT0_bst hT0_n (hT0_ek.symm ▸ hv)
    have h_glb_le : countPureInterblockCascades S T0 seq ≤ B_glb :=
      hg_c ▸ h_glb _ g_seq hG0_n hg_v
    have hD1 : Δ' + 3 = D + 1 := by omega
    rw [hD1] at hcnt_le
    exact le_trans hcnt_le (Nat.add_le_add (Nat.add_le_add h_sum_blk le_rfl) h_glb_le)

  -- Step 1 (sharp): `C^Δ'_2(D * 2^m) ≤ (m + 1) * (D + 1) * (D * 2^m)`.
  have h_k2_pow2 :
      ∀ (m : ℕ) (u : _root_.BinaryTree Unit) (seq : List RightRotOp),
        u.num_nodes = D * 2 ^ m → ValidRightRotSeq Δ' 2 u seq →
        countGappedCascades seq ≤ (m + 1) * (D + 1) * (D * 2 ^ m) := by
    intro m
    induction m with
    | zero =>
      intro u seq hu_n hv
      have hq := h_quad_base 2 u seq hv
      rw [hu_n] at hq
      simp only [Nat.pow_zero, Nat.mul_one] at hq ⊢
      nlinarith
    | succ m ih =>
      intro u seq hu_n hv
      let S := D * 2 ^ m
      have hS1 : 1 ≤ S := by
        have := Nat.one_le_two_pow (n := m); dsimp only [S]; nlinarith
      have hu_2S : u.num_nodes = 2 * S := by rw [hu_n]; dsimp only [S]; ring
      obtain ⟨hpure_imp, b_seqs, hb_spec, hcnt_le⟩ :=
        block_and_typeB_cascade_bound Δ' 2 2 S u seq (by omega) (by omega) hS1 hu_2S hv
      rw [Fin.sum_univ_two, hpure_imp ⟨rfl, rfl⟩] at hcnt_le
      have hb0 := ih (b_seqs 0).1 (b_seqs 0).2 (hb_spec 0).1 (hb_spec 0).2
      have hb1 := ih (b_seqs 1).1 (b_seqs 1).2 (hb_spec 1).1 (hb_spec 1).2
      change countGappedCascades (b_seqs 0).2 ≤ (m + 1) * (D + 1) * S at hb0
      change countGappedCascades (b_seqs 1).2 ≤ (m + 1) * (D + 1) * S at hb1
      have hD1 : Δ' + 3 = D + 1 := by omega
      rw [hD1] at hcnt_le
      have hpow : D * 2 ^ (m + 1) = 2 * S := by dsimp only [S]; ring
      rw [hpow]
      nlinarith

  -- Step 2 (sharp, division-free):
  -- `muCore 0 1 = 16`, `muCore 0 (j+2) = 2^(muCore 0 (j+1)) * muCore 0 (j+1)`, `mu 0 j = 4 * muCore 0 j`;
  -- `muCore (p+1) 1 = mu p 2`, `muCore (p+1) (j+2) = mu p (muCore (p+1) (j+1)) * muCore (p+1) (j+1)`,
  -- `mu (p+1) j = 12 * muCore (p+1) j`.
  let muCore0 : ℕ → ℕ := fun j =>
    match j with
    | 0 => 1
    | j' + 1 => Nat.rec 16 (fun _ acc => 2 ^ acc * acc) j'
  let muCoreStep : (ℕ → ℕ) → ℕ → ℕ := fun prevMu j =>
    match j with
    | 0 => 1
    | j' + 1 => Nat.rec (prevMu 2) (fun _ acc => prevMu acc * acc) j'
  let muPair : ℕ → (ℕ → ℕ) × (ℕ → ℕ) :=
    Nat.rec (muCore0, fun j => 4 * muCore0 j)
      (fun _ prev => (muCoreStep prev.2, fun j => 12 * muCoreStep prev.2 j))
  let muCore : ℕ → ℕ → ℕ := fun p => (muPair p).1
  let mu : ℕ → ℕ → ℕ := fun p => (muPair p).2

  have h_mu_props :
      ∀ p : ℕ,
        (∀ j, 1 ≤ muCore p j) ∧
        (∀ j, muCore p j ≤ mu p j) ∧
        Monotone (mu p) ∧
        (∀ j, ackermann (p + 2) j ≤ mu p j) := by
    intro p
    induction p with
    | zero =>
      have hstep : ∀ j0, muCore 0 (j0 + 1) ≤ muCore 0 (j0 + 2) := fun j0 =>
        Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
      have hpos : ∀ j, 1 ≤ muCore 0 j := by
        rintro (_ | j0)
        · exact le_rfl
        · induction j0 with
          | zero => change 1 ≤ 16; omega
          | succ j0 ih => exact le_trans ih (hstep j0)
      have hle : ∀ j, muCore 0 j ≤ mu 0 j := fun j => by
        change muCore 0 j ≤ 4 * muCore 0 j; omega
      have hmono_c : Monotone (muCore 0) := by
        apply monotone_nat_of_le_succ
        rintro (_ | j0)
        · change 1 ≤ 16; omega
        · exact hstep j0
      have hmono : Monotone (mu 0) := fun a b hab => by
        change 4 * muCore 0 a ≤ 4 * muCore 0 b; exact Nat.mul_le_mul_left 4 (hmono_c hab)
      have hack_c : ∀ j, ackermann 2 j ≤ muCore 0 j := by
        intro j; induction j with
        | zero => exact le_rfl
        | succ j ih =>
          rcases j with _ | j0
          · change 4 ≤ 16; omega
          · change 2 ^ ackermann 2 (j0 + 1) ≤ 2 ^ muCore 0 (j0 + 1) * muCore 0 (j0 + 1)
            exact le_trans (Nat.pow_le_pow_right (by omega) ih)
              (Nat.le_mul_of_pos_right _ (hpos (j0 + 1)))
      exact ⟨hpos, hle, hmono, fun j => le_trans (hack_c j) (hle j)⟩
    | succ p ih_p =>
      obtain ⟨hp_pos, hp_le, hp_mono, hp_ack⟩ := ih_p
      have hmu_pos : ∀ j, 1 ≤ mu p j := fun j => le_trans (hp_pos j) (hp_le j)
      have hstep : ∀ j0, muCore (p + 1) (j0 + 1) ≤ muCore (p + 1) (j0 + 2) := fun j0 =>
        Nat.le_mul_of_pos_left _ (hmu_pos _)
      have hpos : ∀ j, 1 ≤ muCore (p + 1) j := by
        rintro (_ | j0)
        · exact le_rfl
        · induction j0 with
          | zero => exact hmu_pos 2
          | succ j0 ih => exact le_trans ih (hstep j0)
      have hle : ∀ j, muCore (p + 1) j ≤ mu (p + 1) j := fun j => by
        change muCore (p + 1) j ≤ 12 * muCore (p + 1) j; omega
      have hmono_c : Monotone (muCore (p + 1)) := by
        apply monotone_nat_of_le_succ
        rintro (_ | j0)
        · exact hmu_pos 2
        · exact hstep j0
      have hmono : Monotone (mu (p + 1)) := fun a b hab => by
        change 12 * muCore (p + 1) a ≤ 12 * muCore (p + 1) b
        exact Nat.mul_le_mul_left 12 (hmono_c hab)
      have hack_c : ∀ j, ackermann (p + 3) j ≤ muCore (p + 1) j := by
        intro j; induction j with
        | zero => exact le_rfl
        | succ j ih =>
          rcases j with _ | j0
          · exact hp_ack 2
          · change ackermann (p + 2) (ackermann (p + 3) (j0 + 1)) ≤
              mu p (muCore (p + 1) (j0 + 1)) * muCore (p + 1) (j0 + 1)
            exact le_trans (le_trans (hp_ack _) (hp_mono ih))
              (Nat.le_mul_of_pos_right _ (hpos (j0 + 1)))
      exact ⟨hpos, hle, hmono, fun j => le_trans (hack_c j) (hle j)⟩

  -- Step 3 (sharp): `C^Δ'_{2(p+2)}(D * mu p j) ≤ 3 * (D + 1) * j * (D * mu p j)`.
  have h_thresh_bound :
      ∀ (p j : ℕ), 1 ≤ j →
        ∀ (u : _root_.BinaryTree Unit) (seq : List RightRotOp),
          u.num_nodes = D * mu p j →
          ValidRightRotSeq Δ' (2 * (p + 2)) u seq →
          countGappedCascades seq ≤ 3 * (D + 1) * j * (D * mu p j) := by
    intro p
    induction p with
    | zero =>
      have h_in0 : ∀ (j0 : ℕ) (u : _root_.BinaryTree Unit) (seq : List RightRotOp),
          u.num_nodes = D * mu 0 (j0 + 1) →
          ValidRightRotSeq Δ' 4 u seq →
          countGappedCascades seq ≤ 3 * (D + 1) * (j0 + 1) * (D * mu 0 (j0 + 1)) := by
        intro j0
        induction j0 with
        | zero =>
          intro u seq hu_n hv
          change u.num_nodes = D * (4 * 16) at hu_n
          have hu_MS : u.num_nodes = 8 * (8 * D) := by rw [hu_n]; ring
          have h_blk : ∀ w w_seq, w.num_nodes = 8 * D → ValidRightRotSeq Δ' 4 w w_seq →
              countGappedCascades w_seq ≤ D * (8 * D) := by
            intro w w_seq hw hvw
            have hq := h_quad_base 4 w w_seq hvw; rw [hw] at hq; nlinarith
          have h_glb : ∀ g g_seq, g.num_nodes = D * 8 → ValidRightRotSeq Δ' 2 g g_seq →
              countGappedCascades g_seq ≤ 4 * (D + 1) * (D * 8) := fun g g_seq hg hvg =>
            h_k2_pow2 3 g g_seq (by rw [hg]; ring) hvg
          have hc := h_step_comb 2 8 (8 * D) (D * (8 * D)) (4 * (D + 1) * (D * 8))
            (by omega) (by omega) (by omega) h_blk h_glb u seq hu_MS hv
          change countGappedCascades seq ≤ 3 * (D + 1) * 1 * (D * (4 * 16))
          nlinarith
        | succ j0 ih_j =>
          intro u seq hu_n hv
          let q := muCore 0 (j0 + 1)
          have hq1 : 1 ≤ q := (h_mu_props 0).1 (j0 + 1)
          let M := 2 ^ q
          let S := 4 * D * q
          have hu_MS : u.num_nodes = M * S := by
            rw [hu_n]; change D * (4 * (2 ^ q * q)) = M * S; dsimp only [M, S]; ring
          have hS_eq : S = D * mu 0 (j0 + 1) := by
            change 4 * D * q = D * (4 * q); ring
          have h_blk : ∀ w w_seq, w.num_nodes = S → ValidRightRotSeq Δ' 4 w w_seq →
              countGappedCascades w_seq ≤ 3 * (D + 1) * (j0 + 1) * S := by
            intro w w_seq hw hvw; rw [hS_eq] at hw ⊢; exact ih_j w w_seq hw hvw
          have h_glb : ∀ g g_seq, g.num_nodes = D * M → ValidRightRotSeq Δ' 2 g g_seq →
              countGappedCascades g_seq ≤ (q + 1) * (D + 1) * (D * M) :=
            fun g g_seq hg hvg => h_k2_pow2 q g g_seq hg hvg
          have hc := h_step_comb 2 M S (3 * (D + 1) * (j0 + 1) * S)
            ((q + 1) * (D + 1) * (D * M))
            (by omega) Nat.one_le_two_pow (by dsimp only [S]; nlinarith) h_blk h_glb u seq hu_MS hv
          have hglb_le : (q + 1) * (D + 1) * (D * M) ≤ (D + 1) * (M * S) := by
            have h1 : (q + 1) * ((D + 1) * D * M) ≤ (4 * q) * ((D + 1) * D * M) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (q + 1) * (D + 1) * (D * M) = (q + 1) * ((D + 1) * D * M) := by ring
            have h3 : (4 * q) * ((D + 1) * D * M) = (D + 1) * (M * S) := by dsimp only [S]; ring
            omega
          change countGappedCascades seq ≤ 3 * (D + 1) * (j0 + 2) * (D * (4 * (2 ^ q * q)))
          rw [show D * (4 * (2 ^ q * q)) = M * S by dsimp only [M, S]; ring]
          nlinarith
      intro j hj
      rcases j with _ | j0
      · omega
      · exact h_in0 j0
    | succ p ih_p =>
      have h_inS : ∀ (j0 : ℕ) (u : _root_.BinaryTree Unit) (seq : List RightRotOp),
          u.num_nodes = D * mu (p + 1) (j0 + 1) →
          ValidRightRotSeq Δ' (2 * (p + 3)) u seq →
          countGappedCascades seq ≤ 3 * (D + 1) * (j0 + 1) * (D * mu (p + 1) (j0 + 1)) := by
        intro j0
        induction j0 with
        | zero =>
          intro u seq hu_n hv
          let M := mu p 2
          have hM1 : 1 ≤ M := le_trans ((h_mu_props p).1 2) ((h_mu_props p).2.1 2)
          let S := 12 * D
          have hu_MS : u.num_nodes = M * S := by
            rw [hu_n]; change D * (12 * M) = M * S; dsimp only [S]; ring
          have hk_eq : 2 * (p + 2) + 2 = 2 * (p + 3) := by omega
          rw [← hk_eq] at hv
          have h_blk : ∀ w w_seq, w.num_nodes = S →
              ValidRightRotSeq Δ' (2 * (p + 2) + 2) w w_seq →
              countGappedCascades w_seq ≤ D * S := by
            intro w w_seq hw hvw
            have hq := h_quad_base (2 * (p + 2) + 2) w w_seq hvw
            have h12 : 12 * countGappedCascades w_seq ≤
                2 * (2 * (p + 2) + 2) * countGappedCascades w_seq :=
              Nat.mul_le_mul_right _ (by omega)
            rw [hw] at hq; dsimp only [S] at hq ⊢; nlinarith
          have h_glb : ∀ g g_seq, g.num_nodes = D * M →
              ValidRightRotSeq Δ' (2 * (p + 2)) g g_seq →
              countGappedCascades g_seq ≤ 3 * (D + 1) * 2 * (D * M) :=
            fun g g_seq hg hvg => ih_p 2 (by omega) g g_seq hg hvg
          have hc := h_step_comb (2 * (p + 2)) M S (D * S) (3 * (D + 1) * 2 * (D * M))
            (by omega) hM1 (by dsimp only [S]; omega) h_blk h_glb u seq hu_MS hv
          change countGappedCascades seq ≤ 3 * (D + 1) * 1 * (D * (12 * M))
          dsimp only [S] at hc
          nlinarith
        | succ j0 ih_j =>
          intro u seq hu_n hv
          let J := muCore (p + 1) (j0 + 1)
          have hJ1 : 1 ≤ J := (h_mu_props (p + 1)).1 (j0 + 1)
          let M := mu p J
          have hM1 : 1 ≤ M := le_trans ((h_mu_props p).1 J) ((h_mu_props p).2.1 J)
          let S := 12 * D * J
          have hu_MS : u.num_nodes = M * S := by
            rw [hu_n]; change D * (12 * (M * J)) = M * S; dsimp only [S]; ring
          have hS_eq : S = D * mu (p + 1) (j0 + 1) := by
            change 12 * D * J = D * (12 * J); ring
          have hk_eq : 2 * (p + 2) + 2 = 2 * (p + 3) := by omega
          rw [← hk_eq] at hv
          have h_blk : ∀ w w_seq, w.num_nodes = S →
              ValidRightRotSeq Δ' (2 * (p + 2) + 2) w w_seq →
              countGappedCascades w_seq ≤ 3 * (D + 1) * (j0 + 1) * S := by
            intro w w_seq hw hvw
            rw [hk_eq] at hvw; rw [hS_eq] at hw ⊢; exact ih_j w w_seq hw hvw
          have h_glb : ∀ g g_seq, g.num_nodes = D * M →
              ValidRightRotSeq Δ' (2 * (p + 2)) g g_seq →
              countGappedCascades g_seq ≤ 3 * (D + 1) * J * (D * M) :=
            fun g g_seq hg hvg => ih_p J hJ1 g g_seq hg hvg
          have hc := h_step_comb (2 * (p + 2)) M S
            (3 * (D + 1) * (j0 + 1) * S) (3 * (D + 1) * J * (D * M))
            (by omega) hM1 (by dsimp only [S]; nlinarith) h_blk h_glb u seq hu_MS hv
          have hglb_le : 3 * (D + 1) * J * (D * M) ≤ (D + 1) * (M * S) := by
            have : (D + 1) * (M * S) = 12 * (D + 1) * J * (D * M) := by dsimp only [S]; ring
            nlinarith
          change countGappedCascades seq ≤ 3 * (D + 1) * (j0 + 2) * (D * (12 * (M * J)))
          rw [show D * (12 * (M * J)) = M * S by dsimp only [M, S]; ring]
          nlinarith
      intro j hj
      rcases j with _ | j0
      · omega
      · simpa [show p + 1 + 2 = p + 3 by omega] using h_inS j0

  -- Step 4: pad any `1 ≤ N ≤ A_i(1)` into `M1 = D * mu (i - 2) 1`.
  let p := i - 2
  have hi_eq : i = p + 2 := by omega
  let M1 := D * mu p 1
  have hack_le : ackermann (p + 2) 1 ≤ mu p 1 := (h_mu_props p).2.2.2 1
  have hN_le_M1 : N ≤ M1 := by rw [hi_eq] at hN_ack; dsimp only [M1]; nlinarith
  have hM1_bound : ∀ v v_seq, v.num_nodes = M1 → ValidRightRotSeq Δ' (2 * i) v v_seq →
      countGappedCascades v_seq ≤ (3 * (Δ' + 3)) * M1 := by
    intro v v_seq hv_n hv_s
    rw [hi_eq] at hv_s
    have h1 := h_thresh_bound p 1 le_rfl v v_seq hv_n hv_s
    have hD3 : D + 1 = Δ' + 3 := by omega
    rw [hD3] at h1
    simpa [M1, Nat.mul_assoc] using h1
  have h_final := h_superadd_pad (2 * i) (3 * (Δ' + 3)) N M1 hN_pos hN_le_M1 hM1_bound
    init0 seq0 hinit0_nodes hvalid0
  nlinarith

/-- **Theorem 4.1 (sharp natural-number form)** (`thm:mod2-cascade`, Appendix C):
For all `i ≥ 1`, `Δ' ≥ 0`, and `1 ≤ N ≤ A_i(1)`, every pure-right-rotation trajectory on an
`N`-node BST executes at most `6 * (Δ' + 3) * N` `Δ'`-gapped right `(2i)`-cascades. -/
theorem thm_4_1_mod2_cascade_sharp :
    ∀ (i Δ' N : ℕ) {α : Type} [LinearOrder α]
      (B₀ : BinaryTree α) (traj : List (RightCascadeTrajStep α)),
      1 ≤ i → 1 ≤ N → N ≤ ackermann i 1 →
      B₀.IsBST → B₀.num_nodes = N →
      ValidRightCascadeTraj Δ' (2 * i) B₀ traj →
      countCascadeBatches traj ≤ 6 * (Δ' + 3) * N := by
  intro i Δ' N α _ B₀ traj hi hN hN_ack hB₀ hn₀ htraj
  by_cases hi2 : 2 ≤ i
  · obtain ⟨seq, hval, hcnt⟩ := traj_to_rightRotSeq Δ' (2 * i) B₀ traj hB₀ htraj
    have hn_ek : (SplayDeque.Direct.eraseKeys B₀).num_nodes = N := by
      rw [eraseKeys_num_nodes, hn₀]
    rw [← hcnt]
    exact gapped_right_cascade_bound_sharp i Δ' N _ seq hi2 hN hN_ack hn_ek hval
  · have hi1 : i = 1 := by omega
    subst hi1
    have hack1 : ackermann 1 1 = 2 := rfl
    rw [countCascadeBatches_eq_zero_of_le_two Δ' B₀ traj hB₀ (by omega) htraj]
    exact Nat.zero_le _

/-- **Theorem 4.1 (`C_casc = 18`)** (`thm:mod2-cascade`, `main_v4.tex`):
`IsCascadeBoundConst 18`, since `6 * (Δ' + 3) ≤ 18 * (Δ' + 1)` for all `Δ' : ℕ`. -/
theorem thm_4_1_mod2_cascade_18 : IsCascadeBoundConst 18 := by
  refine ⟨by norm_num, ?_⟩
  intro i Δ' N α _ B₀ traj hi hN hN_ack hB₀ hn₀ htraj
  have h1 := thm_4_1_mod2_cascade_sharp i Δ' N B₀ traj hi hN hN_ack hB₀ hn₀ htraj
  have h2 : countCascadeBatches traj ≤ 18 * (Δ' + 1) * N :=
    le_trans h1 (Nat.mul_le_mul_right N (by omega))
  exact_mod_cast h2

end Solution.V4Cascades
