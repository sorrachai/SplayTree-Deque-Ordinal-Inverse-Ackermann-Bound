module

public import Challenge.V4Definitions
public import Solution.Ackermann
public import Solution.BSTProjections
public import Solution.FoldedLaws
public import Solution.TamariPreorder
public import Solution.ScaleWeights
public import Solution.BucketLeafB1
public import Solution.BucketB3PostEscape
public import Solution.BucketB3GapsExit
public import Solution.BucketB2Pass
public import Solution.V3Bridge

/-!
# Section 5 (`main_v4.tex`) Multi-Scale Contraction Pass Theorems (`Solution.V4Pass`)

Exports the `main_v4.tex` Section 5 theorems over `FoldedPopProcess P`:

1. `v4_rotation_partition` — 4-way partition of `proc.rInt` into `leafRotations`,
   `climbingRotations`, `sameScaleRotations`, `descendingRotations`;
2. `obs_5_3_scale_floor_v4` — scale floors, `|𝒫_ℓ| ≤ P / (w_ℓ i_ℓ^2)`, and
   `2 ≤ K_X ≤ A_{i_ℓ}(1)`;
3. `lem_5_6_bucket_leaf_v4` — v4 leaf rotations `bLeafExit ∪ bLeafAct`;
4. `lem_5_7_bucket_climbing_v4` — climbing rotations `b1 ∪ bLeafPre` with proper-ancestor
   chain step (Part 1), terminal count (Part 2), total and entry bounds (Part 3);
5. `lem_5_11_b3_quotient_v4` — block-root summary BST with single-rotation equality (Part 2)
   and exact phase-bridge restriction `G_{p+1} = restrictTree G_p {c | p + 2 ≤ c}` (Part 3);
6. `lem_5_12_b3_gaps_v4` — unguarded per-lead-block right-reach (Part 1) and all-gaps witness
   bound `totalU < 15 * P` without `isWitA2` or `scaleI < g` (Part 2);
7. `lem_5_13_bucket_same_scale_v4` — same-scale partition and explicit `O(P)` lead-exit bound;
8. `lem_5_14_bucket_descending_v4` — descending rotations with `≤ P + r (5 P + |ℛ_=|)`;
9. `thm_5_2_mod3_pass_of_casc` — `C_casc`-parametric pass theorem (`C_pass = 18 C_casc + 706`).
-/

section Wiring

private abbrev w_lem_A_1 := Solution.Ackermann.lem_A_1_ack_basic
private abbrev w_fact_3_3 := @Solution.BSTProjections.lem_3_1_bst_projection
private abbrev w_prop_4_2 := Solution.TamariPreorder.prop_4_1_right_reach
private abbrev w_lem_3_8 := Solution.FoldedLaws.lem_3_6_folded_laws
private abbrev w_lem_5_4_base := Solution.ScaleWeights.lem_5_1_tree_weights
private abbrev w_lem_5_6 {M : ℕ} :=
  Solution.BucketLeafB1.lem_5_2_bucket_leaf (@w_lem_3_8) (M := M)
private abbrev w_lem_5_7_base :=
  Solution.BucketLeafB1.lem_5_3_bucket_b1 (@w_lem_3_8) (@w_lem_5_4_base)
private abbrev w_lem_5_8 :=
  Solution.BucketLeafB1.lem_5_4_bucket_b3_intra (@w_lem_3_8) (@w_lem_5_4_base)
private abbrev w_lem_5_9 := Solution.BucketB3PostEscape.lem_5_5_b3_post
private abbrev w_lem_5_10_base :=
  Solution.BucketB3PostEscape.lem_5_6_b3_escape (@w_lem_3_8) (@w_lem_5_4_base)
private abbrev w_lem_5_11 :=
  Solution.BucketB3PostEscape.lem_5_7_b3_quotient (@w_fact_3_3)
private abbrev w_lem_5_12_base :=
  Solution.BucketB3GapsExit.lem_5_8_b3_gaps
    (@w_fact_3_3) (@w_lem_3_8) (@w_lem_5_6) (@w_lem_5_7_base) (@w_lem_5_8) (@w_lem_5_11)
private abbrev w_lem_5_13_base :=
  Solution.BucketB3GapsExit.lem_5_9_bucket_b3_exit
    (@w_lem_A_1) (@w_fact_3_3) (@w_lem_3_8) (@w_prop_4_2) (@w_lem_5_4_base) (@w_lem_5_6)
    (@w_lem_5_7_base) (@w_lem_5_8) (@w_lem_5_9) (@w_lem_5_10_base) (@w_lem_5_11)
private abbrev w_lem_5_14_base :=
  Solution.BucketB2Pass.lem_5_10_bucket_b2
    (@w_lem_3_8) (@w_lem_5_4_base) (@w_lem_5_7_base) (@w_lem_5_13_base)

end Wiring

public section

namespace Solution.V4Pass

open SplayTree

/-! ## 1. 4-Way Rotation Partition (`v4_rotation_partition`) -/

private theorem partSepScale_range {M P u v : ℕ}
    (chain : Fin (M + 1) → List IntervalBlock)
    (hu1 : 1 ≤ u) (huP : u ≤ P) (hv1 : 1 ≤ v) (hvP : v ≤ P) :
    1 ≤ partSepScale P chain u v ∧ partSepScale P chain u v ≤ M + 1 :=
  Solution.BucketLeafB1.Core.partSepScale_bounds P chain hu1 huP hv1 hvP

/-- The four `main_v4.tex` rotation buckets (`leafRotations`, `climbingRotations`,
`sameScaleRotations`, `descendingRotations`) form a pairwise-disjoint partition of `proc.rInt`,
and their cardinalities sum to `proc.J`. -/
theorem v4_rotation_partition {M : ℕ} (P : ℕ) (hP : 1 ≤ P) (_hM : 1 ≤ M)
    (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock)
    (_hChain : IsNestedPartitionChain P chain) :
    let rLeaf := leafRotations P proc chain
    let rUp := climbingRotations P proc chain
    let rEq := sameScaleRotations P proc chain
    let rDown := descendingRotations P proc chain
    Disjoint rLeaf rUp ∧ Disjoint rLeaf rEq ∧ Disjoint rLeaf rDown ∧
    Disjoint rUp rEq ∧ Disjoint rUp rDown ∧ Disjoint rEq rDown ∧
    proc.rInt = rLeaf ∪ rUp ∪ rEq ∪ rDown ∧
    proc.J = rLeaf.card + rUp.card + rEq.card + rDown.card := by
  dsimp only
  set rLeaf := leafRotations P proc chain
  set rUp := climbingRotations P proc chain
  set rEq := sameScaleRotations P proc chain
  set rDown := descendingRotations P proc chain
  have hdisj_LU : Disjoint rLeaf rUp := by
    refine Finset.disjoint_left.mpr fun e hL hU => ?_
    simp only [rLeaf, leafRotations, rUp, climbingRotations, bLeafExit, bLeafAct, b1, bLeafPre,
      Finset.mem_union, Finset.mem_filter] at hL hU
    rcases hL with ⟨_, hρ, hlo, _⟩ | ⟨_, hρ, hlo, _⟩ <;>
      rcases hU with ⟨_, _, _, hρM⟩ | ⟨_, _, hlt⟩ <;> omega
  have hdisj_LE : Disjoint rLeaf rEq := by
    refine Finset.disjoint_left.mpr fun e hL hE => ?_
    simp only [rLeaf, leafRotations, rEq, sameScaleRotations, bLeafExit, bLeafAct, b3,
      Finset.mem_union, Finset.mem_filter] at hL hE
    rcases hL with ⟨_, hρ, _, _⟩ | ⟨_, hρ, _, _⟩ <;> omega
  have hdisj_LD : Disjoint rLeaf rDown := by
    refine Finset.disjoint_left.mpr fun e hL hD => ?_
    simp only [rLeaf, leafRotations, rDown, descendingRotations, bLeafExit, bLeafAct, b2,
      Finset.mem_union, Finset.mem_filter] at hL hD
    rcases hL with ⟨_, hρ, _, _⟩ | ⟨_, hρ, _, _⟩ <;> omega
  have hdisj_UE : Disjoint rUp rEq := by
    refine Finset.disjoint_left.mpr fun e hU hE => ?_
    simp only [rUp, climbingRotations, rEq, sameScaleRotations, b1, bLeafPre, b3,
      Finset.mem_union, Finset.mem_filter] at hU hE
    rcases hU with ⟨_, _, hlt, _⟩ | ⟨_, hρ, _⟩ <;> omega
  have hdisj_UD : Disjoint rUp rDown := by
    refine Finset.disjoint_left.mpr fun e hU hD => ?_
    simp only [rUp, climbingRotations, rDown, descendingRotations, b1, bLeafPre, b2,
      Finset.mem_union, Finset.mem_filter] at hU hD
    rcases hU with ⟨_, _, hlt, _⟩ | ⟨_, hρ, _⟩ <;> omega
  have hdisj_ED : Disjoint rEq rDown := by
    refine Finset.disjoint_left.mpr fun e hE hD => ?_
    simp only [rEq, sameScaleRotations, rDown, descendingRotations, b3, b2,
      Finset.mem_filter] at hE hD
    omega
  have hunion : proc.rInt = rLeaf ∪ rUp ∪ rEq ∪ rDown := by
    ext e
    constructor
    · intro he
      obtain ⟨hs1, hsx, hxy, hyz, hzP, _, _⟩ := (w_lem_3_8 P hP proc).2.1.2 e he
      obtain ⟨hlam1, hlamM1⟩ := partSepScale_range (P := P) (u := e.s) (v := e.x) chain
        hs1 (by omega) (by omega) (by omega)
      obtain ⟨hrho1, hrhoM1⟩ := partSepScale_range (P := P) (u := e.x) (v := e.y) chain
        (by omega) (by omega) (by omega) (by omega)
      by_cases hρtop : partSepScale P chain e.x e.y = M + 1
      · set Q := blockAt (chain (Fin.last M)) e.x
        by_cases hs_lt : e.s < Q.lo
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨he, hρtop, hs_lt⟩))))
        · by_cases hz_gt : Q.hi < e.z
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨he, hρtop, by dsimp only [Q] at *; omega, hz_gt⟩))))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨he, hρtop, by dsimp only [Q] at *; omega,
                  by dsimp only [Q] at *; omega⟩))))
      · have hρM : partSepScale P chain e.x e.y ≤ M := by omega
        rcases lt_trichotomy (partSepScale P chain e.s e.x) (partSepScale P chain e.x e.y)
          with hlt | heq | hgt
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨he, hlam1, hlt, hρM⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, hlam1, heq, hρM⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, hrho1, hgt, hlamM1⟩)
    · intro he
      simp only [rLeaf, leafRotations, rUp, climbingRotations, rEq, sameScaleRotations,
        rDown, descendingRotations, bLeafExit, bLeafAct, b1, bLeafPre, b3, b2,
        Finset.mem_union, Finset.mem_filter] at he
      rcases he with (((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
  have hcard : proc.J = rLeaf.card + rUp.card + rEq.card + rDown.card := by
    unfold FoldedPopProcess.J
    rw [hunion,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj_LD, hdisj_UD⟩, hdisj_ED⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_LE, hdisj_UE⟩),
      Finset.card_union_of_disjoint hdisj_LU]
  exact ⟨hdisj_LU, hdisj_LE, hdisj_LD, hdisj_UE, hdisj_UD, hdisj_ED, hunion, hcard⟩


/-! ## 2. Observation 5.3: Block Size Floors and Upper Bounds (`obs_5_3_scale_floor_v4`) -/

private theorem splitIntervalBySize_sizes (X : IntervalBlock) (S : ℕ)
    (hX : X.lo ≤ X.hi) (hS : 1 ≤ S) (h2S : 2 * S ≤ X.size) :
    let subs := splitIntervalBySize X S
    subs.length = X.size / S ∧
    (∀ Y ∈ subs, Y.lo ≤ Y.hi ∧ S ≤ Y.size ∧ Y.size < 2 * S) ∧
    (subs.map IntervalBlock.size).sum = X.size := by
  dsimp only [splitIntervalBySize]
  set sz := X.size
  have hsz : sz = X.hi - X.lo + 1 := by simp [sz, IntervalBlock.size, hX]
  have hnot_small : ¬ (S = 0 ∨ sz < 2 * S) := by omega
  simp only [hnot_small, ↓reduceIte]
  set K := sz / S
  have hK2 : 2 ≤ K := (Nat.le_div_iff_mul_le hS).mpr h2S
  have hdiv_mod : K * S + sz % S = sz := by
    have := Nat.div_add_mod sz S
    dsimp only [K]
    nlinarith
  have hmod_lt : sz % S < S := Nat.mod_lt sz hS
  have hKS_le : K * S ≤ sz := Nat.div_mul_le_self sz S
  let f : ℕ → IntervalBlock := fun idx =>
    if idx + 1 < K then ⟨X.lo + idx * S, X.lo + (idx + 1) * S - 1⟩
    else ⟨X.lo + idx * S, X.hi⟩
  refine ⟨by simp, ?_, ?_⟩
  · intro Y hY
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hY
    rw [List.mem_range] at hidx
    by_cases hlt : idx + 1 < K
    · simp only [hlt, ↓reduceIte, IntervalBlock.size]
      have hmul : idx * S + S = (idx + 1) * S := by ring
      have hle : X.lo + idx * S ≤ X.lo + (idx + 1) * S - 1 := by omega
      simp only [hle, ↓reduceIte, true_and]
      omega
    · have hidx_eq : idx = K - 1 := by omega
      subst hidx_eq
      simp only [hlt, ↓reduceIte, IntervalBlock.size]
      have hmul : (K - 1) * S + S = K * S := by
        have : K - 1 + 1 = K := by omega
        nlinarith
      have hle : X.lo + (K - 1) * S ≤ X.hi := by omega
      simp only [hle, ↓reduceIte, true_and]
      omega
  · have hrange : List.range K = List.range (K - 1) ++ [K - 1] := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega]
      exact List.range_succ
    rw [hrange, List.map_append, List.map_append, List.sum_append,
        List.map_singleton, List.map_singleton, List.sum_singleton]
    have hpref : ∀ m : ℕ, m ≤ K - 1 →
        (((List.range m).map f).map IntervalBlock.size).sum = m * S := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
            List.map_singleton, List.map_singleton, List.sum_singleton, ih (by omega)]
        have hlt : m + 1 < K := by omega
        have hfm : (f m).size = S := by
          simp only [f, hlt, ↓reduceIte, IntervalBlock.size]
          have hmul : m * S + S = (m + 1) * S := by ring
          have hle : X.lo + m * S ≤ X.lo + (m + 1) * S - 1 := by omega
          simp only [hle, ↓reduceIte]
          omega
        rw [hfm]
        ring
    have hlast : (f (K - 1)).size = S + sz % S := by
      have hnlt : ¬ (K - 1 + 1 < K) := by omega
      simp only [f, hnlt, ↓reduceIte, IntervalBlock.size]
      have hmul : (K - 1) * S + S = K * S := by
        have : K - 1 + 1 = K := by omega
        nlinarith
      have hle : X.lo + (K - 1) * S ≤ X.hi := by omega
      simp only [hle, ↓reduceIte]
      omega
    have hmul : (K - 1) * S + S = K * S := by
      have : K - 1 + 1 = K := by omega
      nlinarith
    have hpref' := hpref (K - 1) le_rfl
    change (((List.range (K - 1)).map f).map IntervalBlock.size).sum + (f (K - 1)).size = sz
    rw [hpref', hlast]
    omega

private theorem scaleTreePartitionLevel_sizes {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) :
    ∀ k ≤ M,
      let parts := scaleTreePartitionLevel T P k
      (∀ B ∈ parts, B.lo ≤ B.hi ∧ scaleS T P k ≤ B.size ∧ B.size < 2 * scaleS T P k) ∧
      (parts.map IntervalBlock.size).sum = P := by
  intro k
  induction k with
  | zero =>
    intro _
    have hP : 1 ≤ P := hValid.1
    have hP0 : P ≠ 0 := by omega
    simp only [scaleTreePartitionLevel, hP0, ↓reduceIte, scaleS]
    refine ⟨?_, ?_⟩
    · intro B hB
      simp only [List.mem_singleton] at hB; subst hB
      simp only [IntervalBlock.size, hP, ↓reduceIte, true_and]
      omega
    · simp only [List.map_singleton, List.sum_singleton, IntervalBlock.size, hP, ↓reduceIte]
      omega
  | succ k ih =>
    intro hkM
    obtain ⟨hprev_bds, hprev_sum⟩ := ih (by omega)
    have hSpos : 1 ≤ scaleS T P (k + 1) :=
      Solution.BucketB3PostEscape.Internal57.scaleS_pos T P hValid.1 (k + 1)
    have hhalf : 2 * scaleS T P (k + 1) ≤ scaleS T P k := hValid.2.2 ⟨k, by omega⟩
    dsimp only [scaleTreePartitionLevel]
    have hflat_sum : ∀ xs : List IntervalBlock,
        (∀ X ∈ xs, X.lo ≤ X.hi ∧ scaleS T P k ≤ X.size) →
        ((xs.flatMap (fun X => splitIntervalBySize X (scaleS T P (k + 1)))).map
          IntervalBlock.size).sum = (xs.map IntervalBlock.size).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons X rest ihr =>
        intro hxs
        obtain ⟨hXle, hXsz⟩ := hxs X List.mem_cons_self
        have hsp := (splitIntervalBySize_sizes X (scaleS T P (k + 1)) hXle hSpos
          (by omega)).2.2
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, hsp, ihr (fun Y hY => hxs Y (List.mem_cons_of_mem _ hY))]
    refine ⟨?_, ?_⟩
    · intro B hB
      obtain ⟨X, hX, hBX⟩ := List.mem_flatMap.mp hB
      obtain ⟨hXle, hXsz, _⟩ := hprev_bds X hX
      exact (splitIntervalBySize_sizes X (scaleS T P (k + 1)) hXle hSpos (by omega)).2.1 B hBX
    · rw [hflat_sum _ (fun X hX => ⟨(hprev_bds X hX).1, (hprev_bds X hX).2.1⟩), hprev_sum]

private theorem list_length_mul_le_sum {α : Type*} (f : α → ℕ) (S : ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, S ≤ f x) → xs.length * S ≤ (xs.map f).sum
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := list_length_mul_le_sum f S xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    nlinarith

/-- **Observation 5.3** (`obs:scale-floor`, `main_v4.tex`):
At every scale `1 ≤ ℓ ≤ M`, `i_ℓ ≥ 5`, `w_ℓ ≥ 4`, `N_ℓ ≥ 25 w_ℓ ≥ 100`, `N_{ℓ-1} ≥ 2 N_ℓ ≥ 200`,
`|𝒫_ℓ| ≤ P / (w_ℓ i_ℓ^2)`, and every block `X ∈ 𝒫_{ℓ-1}` has `2 ≤ K_X ≤ A_{i_ℓ}(1)`
sub-blocks in `𝒫_ℓ`. -/
theorem obs_5_3_scale_floor_v4 (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T)
    (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓM : ℓ ≤ M) :
    5 ≤ scaleI T P ℓ ∧
    4 ≤ leafWeight T ℓ ∧
    25 * leafWeight T ℓ ≤ scaleS T P ℓ ∧
    100 ≤ scaleS T P ℓ ∧
    2 * scaleS T P ℓ ≤ scaleS T P (ℓ - 1) ∧
    200 ≤ scaleS T P (ℓ - 1) ∧
    (let parts := scaleTreePartitionLevel T P ℓ
     parts.length * (leafWeight T ℓ * (scaleI T P ℓ) ^ 2) ≤ P ∧
     parts.length ≤ P / (leafWeight T ℓ * (scaleI T P ℓ) ^ 2) ∧
     (parts.length : ℝ) ≤ (P : ℝ) / ((leafWeight T ℓ : ℝ) * (scaleI T P ℓ : ℝ) ^ 2)) ∧
    (∀ X ∈ scaleTreePartitionLevel T P (ℓ - 1),
      let K_X := (childSubblocks (scaleTreePartitionLevel T P ℓ) X).length
      2 ≤ K_X ∧ K_X ≤ ackermann (scaleI T P ℓ) 1) := by
  obtain ⟨hi5, hw4, h25w, h100, hhalf, h200⟩ :=
    Solution.V3Bridge.obs_5_3_scale_floor P r M T hValid ℓ hℓ1 hℓM
  have hS_eq : scaleS T P ℓ = leafWeight T ℓ * (scaleI T P ℓ) ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simp [scaleS, scaleI]
  have hS_pos : 0 < leafWeight T ℓ * (scaleI T P ℓ) ^ 2 := by omega
  obtain ⟨hℓ_bds, hℓ_sum⟩ := scaleTreePartitionLevel_sizes hValid ℓ hℓM
  have hmul_le : (scaleTreePartitionLevel T P ℓ).length *
      (leafWeight T ℓ * (scaleI T P ℓ) ^ 2) ≤ P := by
    calc (scaleTreePartitionLevel T P ℓ).length * (leafWeight T ℓ * (scaleI T P ℓ) ^ 2)
        = (scaleTreePartitionLevel T P ℓ).length * scaleS T P ℓ := by rw [← hS_eq]
      _ ≤ ((scaleTreePartitionLevel T P ℓ).map IntervalBlock.size).sum :=
          list_length_mul_le_sum IntervalBlock.size (scaleS T P ℓ) _
            (fun B hB => (hℓ_bds B hB).2.1)
      _ = P := hℓ_sum
  have hdiv_le : (scaleTreePartitionLevel T P ℓ).length ≤
      P / (leafWeight T ℓ * (scaleI T P ℓ) ^ 2) :=
    (Nat.le_div_iff_mul_le hS_pos).mpr hmul_le
  have hreal_le : ((scaleTreePartitionLevel T P ℓ).length : ℝ) ≤
      (P : ℝ) / ((leafWeight T ℓ : ℝ) * (scaleI T P ℓ : ℝ) ^ 2) := by
    have hdenom_pos : (0 : ℝ) < (leafWeight T ℓ : ℝ) * (scaleI T P ℓ : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((leafWeight T ℓ * (scaleI T P ℓ) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hS_pos
      simpa using this
    rw [le_div_iff₀ hdenom_pos]
    exact_mod_cast hmul_le
  refine ⟨hi5, hw4, h25w, h100, hhalf, h200, ⟨hmul_le, hdiv_le, hreal_le⟩, ?_⟩
  intro X hX
  dsimp only
  let ℓ' : Fin M := ⟨ℓ - 1, by omega⟩
  have hℓ'_val : ℓ'.val + 1 = ℓ := by simp [ℓ']; omega
  have hX_chain : X ∈ scaleTreePartitionChain T P M ℓ'.castSucc := by
    simpa [scaleTreePartitionChain, ℓ'] using hX
  have hsplit : childSubblocks (scaleTreePartitionLevel T P ℓ) X =
      splitIntervalBySize X (scaleS T P ℓ) := by
    have h := Solution.BucketB3PostEscape.Internal57.childSubblocks_eq_split hValid ℓ' X hX_chain
    simpa [scaleTreePartitionChain, ℓ', hℓ'_val] using h
  obtain ⟨hprev_bds, _⟩ := scaleTreePartitionLevel_sizes hValid (ℓ - 1) (by omega)
  obtain ⟨hXle, hX_ge, hX_lt⟩ := hprev_bds X hX
  have hlen := (splitIntervalBySize_sizes X (scaleS T P ℓ) hXle (by omega) (by omega)).1
  rw [hsplit, hlen]
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega), ?_⟩
  have hdiv_le_sz : X.size / scaleS T P ℓ ≤ X.size := Nat.div_le_self _ _
  have hα_le : 2 * scaleS T P (ℓ - 1) ≤ ackermann (alpha0 (2 * scaleS T P (ℓ - 1))) 1 :=
    Solution.V3Bridge.alpha0_spec_le (2 * scaleS T P (ℓ - 1))
  have hrow : ackermann (alpha0 (2 * scaleS T P (ℓ - 1))) 1 ≤ ackermann (scaleI T P ℓ) 1 := by
    have hstep := (w_lem_A_1.1.2.2.1 (scaleI T P ℓ) 1 (by omega) le_rfl).1
    have hsub : scaleI T P ℓ - 1 = alpha0 (2 * scaleS T P (ℓ - 1)) := by
      unfold scaleI; omega
    rwa [hsub] at hstep
  omega


/-! ## 3. Lemma 5.6: Leaf Rotations (`lem_5_6_bucket_leaf_v4`) -/

/-- **Lemma 5.6** (`lem:bucket-leaf`, `main_v4.tex`):
The v4 leaf bucket `leafRotations = bLeafExit ∪ bLeafAct` is a disjoint union with
`|bLeafExit| ≤ P` and `|bLeafAct| = ∑_{Q ∈ 𝒫_M} J(H_Q)` for leaf subprocesses `H_Q`
of size `|Q|`. -/
theorem lem_5_6_bucket_leaf_v4 {M : ℕ} (P : ℕ) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock)
    (hChain : IsNestedPartitionChain P chain) :
    let leaves := chain (Fin.last M)
    Disjoint (bLeafExit P proc chain) (bLeafAct P proc chain) ∧
    (bLeafExit P proc chain).card ≤ P ∧
    (leafRotations P proc chain).card =
      (bLeafExit P proc chain).card + (bLeafAct P proc chain).card ∧
    (leaves.map IntervalBlock.size).sum = P ∧
    (∀ Q ∈ leaves, 1 ≤ Q.size) ∧
    ∃ subProcs : (Q : IntervalBlock) → Q ∈ leaves → FoldedPopProcess Q.size,
      (bLeafAct P proc chain).card =
        (leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum ∧
      (leafRotations P proc chain).card ≤
        P + (leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum := by
  dsimp only
  obtain ⟨_, hexit_le, _, hsum, hpos, subProcs, hact_eq, _⟩ :=
    w_lem_5_6 P hP hM proc chain hChain
  have hdisj : Disjoint (bLeafExit P proc chain) (bLeafAct P proc chain) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    simp only [bLeafExit, bLeafAct, Finset.mem_filter] at h1 h2
    omega
  have hcard : (leafRotations P proc chain).card =
      (bLeafExit P proc chain).card + (bLeafAct P proc chain).card :=
    Finset.card_union_of_disjoint hdisj
  exact ⟨hdisj, hexit_le, hcard, hsum, hpos, subProcs, hact_eq, by
    rw [hcard, hact_eq]; exact Nat.add_le_add_right hexit_le _⟩


/-! ## 4. Lemma 5.7: Climbing Rotations (`lem_5_7_bucket_climbing_v4`) -/

private theorem lcp_prefix_left {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), longestCommonPrefix xs ys <+: xs
  | [], _ => ⟨[], by simp [longestCommonPrefix]⟩
  | x :: xs, [] => ⟨x :: xs, by simp [longestCommonPrefix]⟩
  | x :: xs, y :: ys => by
    unfold longestCommonPrefix
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      obtain ⟨rest, hrest⟩ := lcp_prefix_left xs ys
      exact ⟨rest, by simp [hrest]⟩
    · simp only [hxy, ↓reduceIte]
      exact ⟨x :: xs, by simp⟩

private theorem isPrefix_of_both_prefix_len_lt {α : Type*} {p₁ p₂ L : List α}
    (h1 : p₁ <+: L) (h2 : p₂ <+: L) (hlen : p₁.length < p₂.length) :
    p₁ <+: p₂ ∧ p₁ ≠ p₂ := by
  have hne : p₁ ≠ p₂ := fun heq => by rw [heq] at hlen; exact lt_irrefl _ hlen
  obtain ⟨r₁, hr₁⟩ := h1
  obtain ⟨r₂, hr₂⟩ := h2
  have hp1 : p₁ = L.take p₁.length := by rw [← hr₁, List.take_left]
  have hp2 : p₂ = L.take p₂.length := by rw [← hr₂, List.take_left]
  refine ⟨?_, hne⟩
  rw [hp1, hp2]
  exact List.take_prefix_take_left (le_of_lt hlen)

/-- **Lemma 5.7** (`lem:bucket-b1`, `main_v4.tex`):
Parts (1), (2), and (3) verbatim on `climbingRotations := b1 ∪ bLeafPre`,
`climbingTerminal := s1Set ∪ bLeafPre`, and `climbingEntries := eEnter`. -/
theorem lem_5_7_bucket_climbing_v4 (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    let rUp := climbingRotations P proc chain
    let term := climbingTerminal P T proc chain
    let entries := climbingEntries P T proc chain
    term ⊆ rUp ∧
    (∀ e ∈ rUp \ term,
      ∃ eNext ∈ rUp,
        proc.nextCascadeRot? e = some eNext ∧
        eNext.stepIdx = e.stepIdx ∧
        eNext.s = e.s ∧
        eNext.j = e.j + 1 ∧
        eNext.x = e.z ∧
        (partSepScale P chain eNext.x eNext.y = M + 1 ∨
          (partSepScale P chain eNext.x eNext.y ≤ M ∧
            ScaleTree.IsProperAncestor
              (lcaScaleTree T (partSepScale P chain eNext.s eNext.x)
                (partSepScale P chain eNext.x eNext.y))
              (lcaScaleTree T (partSepScale P chain e.s e.x)
                (partSepScale P chain e.x e.y))))) ∧
    (term.card ≤ 2 * P + 2 * sigmaScaleTree T chain ∧
     (term.card : ℝ) < (51 : ℝ) / 25 * (P : ℝ) ∧
     term.card ≤ 3 * P) ∧
    (rUp.card ≤ (r + 1) * term.card ∧
     (rUp.card : ℝ) < (51 : ℝ) / 25 * ((r : ℝ) + 1) * (P : ℝ) ∧
     rUp.card ≤ 3 * (r + 1) * P ∧
     entries.card ≤ term.card ∧
     (entries.card : ℝ) < (51 : ℝ) / 25 * (P : ℝ) ∧
     entries.card ≤ 3 * P) := by
  dsimp only
  set chain := scaleTreePartitionChain T P M
  set rUp := climbingRotations P proc chain
  set term := climbingTerminal P T proc chain
  set entries := climbingEntries P T proc chain
  have hP : 1 ≤ P := hValid.1
  have hr : 1 ≤ r := hValid.2.1.1
  have hM : 1 ≤ M := hValid.2.1.2.1
  have hChain : IsNestedPartitionChain P chain :=
    Solution.BucketB3PostEscape.Internal57.validScaleTree_chain hValid
  obtain ⟨hs1_sub, hs1_le, hs1_real, hb1_le, _, _, hee_le, hee_real⟩ :=
    w_lem_5_7_base P r M T hValid proc
  have hlpre_le : (bLeafPre P proc chain).card ≤ P :=
    (w_lem_5_6 P hP hM proc chain hChain).1
  have hdisj_b1_lpre : Disjoint (b1 P proc chain) (bLeafPre P proc chain) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    simp only [b1, bLeafPre, Finset.mem_filter] at h1 h2
    omega
  have hdisj_s1_lpre : Disjoint (s1Set P T proc chain) (bLeafPre P proc chain) :=
    Finset.disjoint_of_subset_left hs1_sub hdisj_b1_lpre
  have hterm_sub : term ⊆ rUp :=
    Finset.union_subset_union_left hs1_sub
  have hterm_card : term.card = (s1Set P T proc chain).card + (bLeafPre P proc chain).card :=
    Finset.card_union_of_disjoint hdisj_s1_lpre
  have hrUp_card : rUp.card = (b1 P proc chain).card + (bLeafPre P proc chain).card :=
    Finset.card_union_of_disjoint hdisj_b1_lpre
  have h36 := w_lem_3_8 P hP proc
  have hBST : ∀ τ ≤ proc.steps.length, (proc.treeAt τ).IsBST :=
    fun τ hτ => (h36.1.1 τ hτ).1
  have hOrd : ∀ e ∈ proc.rInt, 1 ≤ e.s ∧ e.s < e.x ∧ e.x < e.y ∧ e.y < e.z ∧ e.z ≤ P := by
    intro e he
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := h36.2.1.2 e he
    exact ⟨h1, h2, h3, h4, h5⟩
  refine ⟨hterm_sub, ?_, ?_, ?_⟩
  · -- Part (1): chain-step property
    intro e he_sdiff
    obtain ⟨he_rUp, he_nterm⟩ := Finset.mem_sdiff.mp he_sdiff
    have hb1 : e ∈ b1 P proc chain := by
      rcases Finset.mem_union.mp he_rUp with h | h
      · exact h
      · exact absurd (Finset.mem_union_right _ h) he_nterm
    have hns1 : e ∉ s1Set P T proc chain := fun h => he_nterm (Finset.mem_union_left _ h)
    obtain ⟨eNext, hrN, hfindN, hstepN, hsN, hjN, hxN, hcase⟩ :=
      Solution.BucketLeafB1.Core.b1_not_s1_step
        Solution.BucketLeafB1.ScaleLca53.scaleTree_lca_props
        hValid.2.1 hBST hChain hOrd hb1 hns1
    have hrUpN : eNext ∈ rUp := by
      rcases hcase with h | ⟨h, _⟩
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ h
    refine ⟨eNext, hrUpN, hfindN, hstepN, hsN, hjN, hxN, ?_⟩
    rcases hcase with hpre | ⟨hb1N, hlen_lt⟩
    · left
      exact (Finset.mem_filter.mp hpre).2.1
    · right
      have hρN_le : partSepScale P chain eNext.x eNext.y ≤ M :=
        (Finset.mem_filter.mp hb1N).2.2.2
      refine ⟨hρN_le, ?_⟩
      -- Show `sep(eNext.s, eNext.x) = sep(e.s, e.x)` via ultrametric
      obtain ⟨he_rInt, hlam1, hlamrho, hrhoM⟩ := Finset.mem_filter.mp hb1
      obtain ⟨hs1, hsx, hxy, hyz, hzP⟩ := hOrd e he_rInt
      have hlca_p := Solution.BucketLeafB1.ScaleLca53.scaleTree_lca_props r M T hValid.2.1
        (partSepScale P chain e.s e.x) (partSepScale P chain e.x e.y) hlam1 hlamrho hrhoM
      dsimp only at hlca_p
      set ν := lcaScaleTree T (partSepScale P chain e.s e.x) (partSepScale P chain e.x e.y)
      have hρ_le_m : partSepScale P chain e.x e.y ≤ mEnd T ν := hlca_p.2.2.2.2.2.2.2.1
      have hm_le_M : mEnd T ν ≤ M := hlca_p.2.2.2.2.2.2.2.2.1
      let km : Fin (M + 1) := ⟨mEnd T ν, Nat.lt_succ_of_le hm_le_M⟩
      have hz_le_Q : e.z ≤ (blockAt (chain km) e.y).hi := by
        by_contra hgt
        apply hns1
        rw [s1Set, Finset.mem_filter]
        refine ⟨hb1, ?_⟩
        dsimp only
        simp only [show mEnd T (lcaScaleTree T (partSepScale P chain e.s e.x)
          (partSepScale P chain e.x e.y)) ≤ M from hm_le_M, ↓reduceDIte]
        exact Or.inl (Nat.lt_of_not_le hgt)
      have hbm := Solution.BucketB3PostEscape.Internal57.blockAt_mem_and_unique
        hP (hChain.2.2.1 km)
      have hQy_props := hbm.1 e.y (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hQz_eq : blockAt (chain km) e.z = blockAt (chain km) e.y :=
        hbm.2 (blockAt (chain km) e.y) hQy_props.1 e.z
          (le_trans hQy_props.2.1 (le_of_lt hyz)) hz_le_Q
      have hm_lt_yz : mEnd T ν < partSepScale P chain e.y e.z := by
        have h := Solution.BucketLeafB1.Core.lt_partSepScale_iff hChain
          (u := e.y) (v := e.z) (by omega) (by omega) (by omega) (by omega) km
        exact h.mpr hQz_eq.symm
      have hsep_xz : partSepScale P chain e.x e.z = partSepScale P chain e.x e.y := by
        rw [Solution.V3Bridge.fact_5_5_ultrametric P chain hChain e.x e.y e.z
          (by omega) hxy hyz hzP]
        omega
      have hsep_eq : partSepScale P chain eNext.s eNext.x = partSepScale P chain e.s e.x := by
        rw [hsN, hxN, Solution.V3Bridge.fact_5_5_ultrametric P chain hChain e.s e.x e.z
          hs1 hsx (lt_trans hxy hyz) hzP, hsep_xz]
        omega
      rw [hsep_eq] at hlen_lt ⊢
      exact isPrefix_of_both_prefix_len_lt
        (lcp_prefix_left _ _) (lcp_prefix_left _ _) hlen_lt
  · -- Part (2): terminal count
    have hterm_real : (term.card : ℝ) < (51 : ℝ) / 25 * (P : ℝ) := by
      rw [hterm_card, Nat.cast_add]
      have hlpre_real : ((bLeafPre P proc chain).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hlpre_le
      linarith
    have hterm_3P : term.card ≤ 3 * P := by
      have : (term.card : ℝ) < ((3 * P : ℕ) : ℝ) := by
        push_cast
        have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
        linarith
      exact le_of_lt (by exact_mod_cast this)
    have hterm_le : term.card ≤ 2 * P + 2 * sigmaScaleTree T chain := by
      rw [hterm_card]
      have hs1' : (s1Set P T proc chain).card ≤ P + 2 * sigmaScaleTree T chain := hs1_le
      omega
    exact ⟨hterm_le, hterm_real, hterm_3P⟩
  · -- Part (3): total climbing and entry counts
    have hrUp_le : rUp.card ≤ (r + 1) * term.card := by
      rw [hrUp_card]
      have h1 : (b1 P proc chain).card ≤ r * term.card := by rwa [hterm_card]
      have h2 : (bLeafPre P proc chain).card ≤ term.card := by omega
      nlinarith
    have hterm_real : (term.card : ℝ) < (51 : ℝ) / 25 * (P : ℝ) := by
      rw [hterm_card, Nat.cast_add]
      have hlpre_real : ((bLeafPre P proc chain).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hlpre_le
      linarith
    have hrUp_real : (rUp.card : ℝ) < (51 : ℝ) / 25 * ((r : ℝ) + 1) * (P : ℝ) := by
      have hle_R : (rUp.card : ℝ) ≤ ((r : ℝ) + 1) * (term.card : ℝ) := by exact_mod_cast hrUp_le
      have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hmul := mul_lt_mul_of_pos_left hterm_real hr1_pos
      linarith
    have hrUp_3 : rUp.card ≤ 3 * (r + 1) * P := by
      have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
      have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have : (rUp.card : ℝ) < ((3 * (r + 1) * P : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact le_of_lt (by exact_mod_cast this)
    have hee_le_term : entries.card ≤ term.card := by
      rw [hterm_card]
      exact hee_le
    have hee_3P : entries.card ≤ 3 * P := by
      have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
      have : (entries.card : ℝ) < ((3 * P : ℕ) : ℝ) := by
        push_cast
        change ((eEnter P T proc chain).card : ℝ) < _
        linarith
      exact le_of_lt (by exact_mod_cast this)
    exact ⟨hrUp_le, hrUp_real, hrUp_3, hee_le_term, hee_real, hee_3P⟩


/-! ## 5. Lemma 5.11: Block-Root Summary BST (`lem_5_11_b3_quotient_v4`) -/

private theorem vXp_single_rot_eq
    {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P)
    (ℓ : Fin M) (X : IntervalBlock)
    (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc)
    {p : ℕ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1)
    {e : InternalPopRot}
    (he : e ∈ vXp P proc (scaleTreePartitionChain T P M) (ℓ.val + 1) X p) :
    let chain := scaleTreePartitionChain T P M
    let ℓ_val := ℓ.val + 1
    let subs := childSubblocks (chain ℓ.succ) X
    let b := subblockIndex1 subs e.x
    let q := subblockIndex1 subs e.y
    let Bp := phaseBlockBST P proc chain ℓ_val X p e.stepIdx
    let Gs := phaseSummaryBST P proc chain ℓ_val X p e.stepIdx
    (preorderSummaryBST (rotateRightEdge Bp e.x e.y) (subs.drop p) 1).map (subblockIndex1 subs) =
      rotateRightEdge Gs b q := by
  dsimp only
  open Solution.BucketB3PostEscape.Internal57 in
  have hK2 := validScaleTree_K_X_ge_two hValid ℓ X hX
  obtain ⟨_, _, _, _, hsub_c, hlt_idx, hconsec, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
  obtain ⟨_, htau_le_tEnd, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.tauEmpty_window_bounds hValid proc ℓ X hX hp1 hp2
  obtain ⟨he_rInt, _, hτ_lt_tau, hp1_b, hb_lt_q, hq_le_K, hx_Sb, hy_Sq, hSb_lt_y, hSq_lt_z⟩ :=
    Solution.BucketB3PostEscape.Internal57.mem_vXp_props hValid proc ℓ X hX hp1 hp2 he
  obtain ⟨_, hpop, hpop_mono, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.popStepIdx_and_insStep_props proc
  obtain ⟨hproc_inv, hproc_step⟩ :=
    Solution.BucketB3PostEscape.Internal57.proc_tree_bst_and_step_keys proc
  obtain ⟨hBp_all, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.phaseBlockBST_props (@w_fact_3_3) hValid proc ℓ X hX hp1 hp2
  set chain := scaleTreePartitionChain T P M
  set subs := childSubblocks (chain ℓ.succ) X
  have hp_len : p ≤ subs.length := by omega
  have hp1_len : p + 1 ≤ subs.length := by omega
  obtain ⟨_, _, _, _, hSp1hi_X, _⟩ := hsub_c (p + 1) (Finset.mem_Icc.mpr ⟨by omega, hp1_len⟩)
  have hlink := hconsec p hp1 hp1_len
  set Sp := subblock1 subs p
  set Sp1 := subblock1 subs (p + 1)
  set tEnd := proc.popStepIdx Sp1.lo
  set b := subblockIndex1 subs e.x
  set q := subblockIndex1 subs e.y
  set τ := e.stepIdx
  set I_Xp : Set ℕ := {u : ℕ | Sp.hi < u ∧ u ≤ X.hi}
  have hτ_lt_tEnd : τ < tEnd := lt_of_lt_of_le hτ_lt_tau htau_le_tEnd
  obtain ⟨hτ_r, b1, hop_e, hb1_e, hh_eq, hj1, hjh, hx_sub, hy_sub, hz_sub⟩ :=
    (Solution.BucketB3PostEscape.Internal57.mem_rInt_iff proc e).mp he_rInt
  change proc.steps[τ]'hτ_r = .pop e.s at hop_e
  change proc.b1At τ = some b1 at hb1_e
  have hlaws := Solution.BucketB3PostEscape.Internal57.cartesianExt_step_laws proc hτ_r
  rw [hop_e] at hlaws
  rcases hlaws with ⟨b1', hb1', hb1'_ls, hls_ext, hmin_ext, _, _⟩
  rw [hb1_e] at hb1'; injection hb1' with hb1_eq; subst hb1_eq
  obtain ⟨ht_bst, _⟩ := hproc_inv τ (le_of_lt hτ_r)
  obtain ⟨hext_bst, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.cartesianExt_isBST_and_keys proc (le_of_lt hτ_r)
  set sub := takeThrough (leftSpine (proc.treeAt τ)) b1
  obtain ⟨⟨suff_ls, hsuff_eq⟩, hne_sub, _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.takeThrough_props
      (Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt ht_bst) hb1'_ls
  have hls_ext_sub : leftSpine (cartesianExt proc τ) = sub ++ suff_ls :=
    hls_ext.trans hsuff_eq.symm
  have hz_idx_lt : 2 * e.j + 1 < sub.length := (List.getElem?_eq_some_iff.mp hz_sub).1
  have hx_ls_ext : (leftSpine (cartesianExt proc τ))[2 * e.j - 1]? = some e.x := by
    rw [hls_ext_sub, List.getElem?_append_left (by omega)]; exact hx_sub
  have hy_ls_ext : (leftSpine (cartesianExt proc τ))[(2 * e.j - 1) + 1]? = some e.y := by
    have hidx : (2 * e.j - 1) + 1 = 2 * e.j := by omega
    rw [hidx, hls_ext_sub, List.getElem?_append_left (by omega)]; exact hy_sub
  have hy_ls_ext' : (leftSpine (cartesianExt proc τ))[2 * e.j]? = some e.y := by
    have hidx : (2 * e.j - 1) + 1 = 2 * e.j := by omega
    rwa [hidx] at hy_ls_ext
  have hz_ls_ext : (leftSpine (cartesianExt proc τ))[2 * e.j + 1]? = some e.z := by
    rw [hls_ext_sub, List.getElem?_append_left hz_idx_lt]; exact hz_sub
  have hfb_ext_x := Solution.BucketB3PostEscape.Internal57.firstInBlock?_of_leftSpine_next_gt
    hext_bst hx_ls_ext hy_ls_ext (Finset.mem_Icc.mp hx_Sb) hSb_lt_y
  have hfb_ext_y := Solution.BucketB3PostEscape.Internal57.firstInBlock?_of_leftSpine_next_gt
    hext_bst hy_ls_ext' hz_ls_ext (Finset.mem_Icc.mp hy_Sq) hSq_lt_z
  set Bp := phaseBlockBST P proc chain (ℓ.val + 1) X p τ
  obtain ⟨hBp_bst, hBp_keys⟩ := hBp_all τ (le_of_lt hτ_lt_tEnd)
  have hSc_sub_I : ∀ c ∈ Finset.Icc (p + 1) subs.length, (subblock1 subs c).toSet ⊆ I_Xp := by
    intro c hc w hw
    have hc_b := Finset.mem_Icc.mp hc
    obtain ⟨_, _, _, _, hSchi_X, _⟩ := hsub_c c (Finset.mem_Icc.mpr ⟨by omega, hc_b.2⟩)
    have hSp_lt := hlt_idx p c hp1 (by omega) hc_b.2
    change (subblock1 subs c).lo ≤ w ∧ w ≤ (subblock1 subs c).hi at hw
    exact ⟨by dsimp only [Sp]; omega, by omega⟩
  have hfb_Bp_eq : ∀ c ∈ Finset.Icc (p + 1) subs.length,
      Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp (subblock1 subs c) =
        Solution.BucketB3PostEscape.Internal57.firstInBlock? (cartesianExt proc τ)
          (subblock1 subs c) := by
    intro c hc
    rw [← Solution.BucketB3PostEscape.Internal57.treeRootKey?_restrictTree_eq_firstInBlock? hBp_bst,
        ← Solution.BucketB3PostEscape.Internal57.treeRootKey?_restrictTree_eq_firstInBlock? hext_bst,
        Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X p τ,
        Solution.BucketB3PostEscape.Internal57.restrictTree_restrictTree_of_subset (@w_fact_3_3)
          hext_bst (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)
          (hSc_sub_I c hc)]
  have hb_Icc : b ∈ Finset.Icc (p + 1) subs.length := Finset.mem_Icc.mpr ⟨hp1_b, by omega⟩
  have hq_Icc : q ∈ Finset.Icc (p + 1) subs.length := Finset.mem_Icc.mpr ⟨by omega, hq_le_K⟩
  have hx_sum : e.x ∈ preorderSummarySet Bp (subs.drop p) 1 :=
    (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hBp_bst _ e.x).mpr
      ⟨subblock1 subs b,
        (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len _).mpr ⟨b, hb_Icc, rfl⟩,
        (hfb_Bp_eq b hb_Icc).trans hfb_ext_x⟩
  have hy_sum : e.y ∈ preorderSummarySet Bp (subs.drop p) 1 :=
    (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hBp_bst _ e.y).mpr
      ⟨subblock1 subs q,
        (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len _).mpr ⟨q, hq_Icc, rfl⟩,
        (hfb_Bp_eq q hq_Icc).trans hfb_ext_y⟩
  have hxy_lt : e.x < e.y := by
    have hlt := hlt_idx b q (by omega) hb_lt_q hq_le_K
    have := (Finset.mem_Icc.mp hx_Sb).2
    have := (Finset.mem_Icc.mp hy_Sq).1
    omega
  have hedge_ext : IsRightRotEdge (cartesianExt proc τ) e.x e.y :=
    (Solution.BucketB3PostEscape.Internal57.leftSpine_adj_of_getElem? hext_bst hx_ls_ext hy_ls_ext).2.1
  have hedge_Bp : IsRightRotEdge Bp e.x e.y := by
    rw [show Bp = restrictTree (cartesianExt proc τ) I_Xp from
      Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X p τ]
    exact ((Solution.BucketB3PostEscape.Internal57.h_3_1_rightRot (@w_fact_3_3) hext_bst
      (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _) hxy_lt hedge_ext
      (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)).1
      ⟨hSc_sub_I b hb_Icc (Finset.mem_Icc.mp hx_Sb),
       hSc_sub_I q hq_Icc (Finset.mem_Icc.mp hy_Sq)⟩).1
  have hproj := (Solution.BucketB3PostEscape.Internal57.summary_singleRot_proj
    (@w_fact_3_3) hValid ℓ X hX hp1 hp2 hBp_bst hBp_keys hxy_lt hedge_Bp).2 hb_lt_q hx_sum hy_sum
  have hGs_eq : phaseSummaryBST P proc chain (ℓ.val + 1) X p τ =
      (preorderSummaryBST Bp (subs.drop p) 1).map (subblockIndex1 subs) :=
    Solution.BucketB3PostEscape.Internal57.phaseSummaryBST_eq proc chain ℓ X p τ
  have hrot := hproj.2
  change (preorderSummaryBST (rotateRightEdge Bp e.x e.y) (subs.drop p) 1).map
      (subblockIndex1 subs) =
    rotateRightEdge ((preorderSummaryBST Bp (subs.drop p) 1).map (subblockIndex1 subs)) b q at hrot
  rwa [← hGs_eq] at hrot

private theorem phase_bridge_restrict_eq
    {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P)
    (ℓ : Fin M) (X : IntervalBlock)
    (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc)
    {p : ℕ}
    (hp : p ∈ Finset.Icc 1 ((childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 2)) :
    let chain := scaleTreePartitionChain T P M
    let ℓ_val := ℓ.val + 1
    let subs := childSubblocks (chain ℓ.succ) X
    let tBridge := proc.popStepIdx (subblock1 subs (p + 1)).lo
    phaseSummaryBST P proc chain ℓ_val X (p + 1) tBridge =
      restrictTree (phaseSummaryBST P proc chain ℓ_val X p tBridge) {c : ℕ | p + 2 ≤ c} := by
  dsimp only
  have hp_b := Finset.mem_Icc.mp hp
  have hp1 : 1 ≤ p := hp_b.1
  have hp_le_K1 : p ≤ (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1 := by
    omega
  have hp1_le_K1 : p + 1 ≤
      (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1 := by omega
  obtain ⟨hX1, _, hXP, _, hsub_c, hlt_idx, hconsec, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
  obtain ⟨_, _, htBridge_lt_len, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.tauEmpty_window_bounds hValid proc ℓ X hX hp1 hp_le_K1
  obtain ⟨_, _, hpop_mono, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.popStepIdx_and_insStep_props proc
  obtain ⟨hBp_all, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.phaseBlockBST_props (@w_fact_3_3) hValid proc ℓ X hX
      hp1 hp_le_K1
  obtain ⟨hBp1_all, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.phaseBlockBST_props (@w_fact_3_3) hValid proc ℓ X hX
      (by omega) hp1_le_K1
  set chain := scaleTreePartitionChain T P M
  set subs := childSubblocks (chain ℓ.succ) X
  have hp_len : p ≤ subs.length := by omega
  have hp1_len : p + 1 ≤ subs.length := by omega
  have hp2_len : p + 2 ≤ subs.length := by omega
  obtain ⟨_, _, hX_Sp1lo, hSp1lo_hi, hSp1hi_X, _⟩ :=
    hsub_c (p + 1) (Finset.mem_Icc.mpr ⟨by omega, hp1_len⟩)
  obtain ⟨_, _, hX_Sp2lo, _, hSp2hi_X, _⟩ :=
    hsub_c (p + 2) (Finset.mem_Icc.mpr ⟨by omega, hp2_len⟩)
  have hlink_p := hconsec p hp1 hp1_len
  have hSp1_lt_Sp2 := hlt_idx (p + 1) (p + 2) (by omega) (by omega) hp2_len
  set Sp := subblock1 subs p
  set Sp1 := subblock1 subs (p + 1)
  set Sp2 := subblock1 subs (p + 2)
  set tBridge := proc.popStepIdx Sp1.lo
  have htBridge_le_tEnd1 : tBridge ≤ proc.popStepIdx Sp2.lo :=
    (hpop_mono Sp1.lo (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      Sp2.lo (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.mp (by omega)
  obtain ⟨hBp_bst, hBp_keys⟩ := hBp_all tBridge le_rfl
  obtain ⟨hBp1_bst, hBp1_keys⟩ := hBp1_all tBridge htBridge_le_tEnd1
  set Bp := phaseBlockBST P proc chain (ℓ.val + 1) X p tBridge
  set Bp1 := phaseBlockBST P proc chain (ℓ.val + 1) X (p + 1) tBridge
  set I_Xp : Set ℕ := {u : ℕ | Sp.hi < u ∧ u ≤ X.hi}
  set I_Xp1 : Set ℕ := {u : ℕ | Sp1.hi < u ∧ u ≤ X.hi}
  obtain ⟨hext_bst, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.cartesianExt_isBST_and_keys proc
      (le_of_lt htBridge_lt_len)
  have hI_sub : I_Xp1 ⊆ I_Xp := fun u ⟨h1, h2⟩ => ⟨by omega, h2⟩
  have hBp1_eq : Bp1 = restrictTree Bp I_Xp1 := by
    dsimp only [Bp, Bp1]
    rw [Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X p tBridge,
        Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X (p + 1) tBridge]
    exact (Solution.BucketB3PostEscape.Internal57.restrictTree_restrictTree_of_subset (@w_fact_3_3)
      hext_bst (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _) hI_sub).symm
  have hSc_sub_IXp1 : ∀ c ∈ Finset.Icc (p + 2) subs.length, (subblock1 subs c).toSet ⊆ I_Xp1 := by
    intro c hc w hw
    have hc_b := Finset.mem_Icc.mp hc
    obtain ⟨_, _, _, _, hSchi_X, _⟩ := hsub_c c (Finset.mem_Icc.mpr ⟨by omega, hc_b.2⟩)
    have hlt := hlt_idx (p + 1) c (by omega) (by omega) hc_b.2
    change (subblock1 subs c).lo ≤ w ∧ w ≤ (subblock1 subs c).hi at hw
    exact ⟨by dsimp only [Sp1]; omega, by omega⟩
  have hfb_Bp1_eq : ∀ c ∈ Finset.Icc (p + 2) subs.length,
      Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp1 (subblock1 subs c) =
        Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp (subblock1 subs c) := by
    intro c hc
    rw [← Solution.BucketB3PostEscape.Internal57.treeRootKey?_restrictTree_eq_firstInBlock? hBp1_bst,
        ← Solution.BucketB3PostEscape.Internal57.treeRootKey?_restrictTree_eq_firstInBlock? hBp_bst,
        hBp1_eq,
        Solution.BucketB3PostEscape.Internal57.restrictTree_restrictTree_of_subset (@w_fact_3_3)
          hBp_bst (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)
          (hSc_sub_IXp1 c hc)]
  have hSp1_in_Bp : Sp1.lo ∈ Bp := by
    rw [Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset, hBp_keys, Finset.mem_Icc]
    dsimp only [Sp, Sp1] at hlink_p hSp1lo_hi hSp1hi_X ⊢; omega
  have hfb_Sp1_ne : Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp Sp1 ≠ none := by
    intro hnone
    exact (Solution.BucketB3PostEscape.Internal57.firstInBlock?_eq_none_iff hBp_bst Sp1).mp
      hnone Sp1.lo hSp1_in_Bp ⟨le_rfl, hSp1lo_hi⟩
  obtain ⟨r_p1, hfb_rp1⟩ := Option.ne_none_iff_exists'.mp hfb_Sp1_ne
  obtain ⟨_, hrp1_Sp1⟩ := Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb_rp1
  set S_p : Set ℕ := (preorderSummarySet Bp (subs.drop p) 1 : Set ℕ)
  set S_p1 : Set ℕ := (preorderSummarySet Bp1 (subs.drop (p + 1)) 1 : Set ℕ)
  have hSp_char : ∀ w, w ∈ S_p ↔
      ∃ c ∈ Finset.Icc (p + 1) subs.length,
        Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp (subblock1 subs c) = some w := by
    intro w
    change w ∈ preorderSummarySet Bp (subs.drop p) 1 ↔ _
    rw [Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hBp_bst]
    exact ⟨fun ⟨C, hC, hfb⟩ => by
        obtain ⟨c, hc, rfl⟩ :=
          (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len C).mp hC
        exact ⟨c, hc, hfb⟩,
      fun ⟨c, hc, hfb⟩ =>
        ⟨subblock1 subs c,
          (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len _).mpr ⟨c, hc, rfl⟩,
          hfb⟩⟩
  have hSp1_char : ∀ w, w ∈ S_p1 ↔
      ∃ c ∈ Finset.Icc (p + 2) subs.length,
        Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp (subblock1 subs c) = some w := by
    intro w
    change w ∈ preorderSummarySet Bp1 (subs.drop (p + 1)) 1 ↔ _
    rw [Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hBp1_bst]
    exact ⟨fun ⟨C, hC, hfb⟩ => by
        obtain ⟨c, hc, rfl⟩ :=
          (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp1_len C).mp hC
        exact ⟨c, hc, (hfb_Bp1_eq c hc).symm.trans hfb⟩,
      fun ⟨c, hc, hfb⟩ =>
        ⟨subblock1 subs c,
          (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp1_len _).mpr ⟨c, hc, rfl⟩,
          (hfb_Bp1_eq c hc).trans hfb⟩⟩
  have hSp1_sub_IXp1 : S_p1 ⊆ I_Xp1 := fun w hw => by
    obtain ⟨c, hc, hfb⟩ := (hSp1_char w).mp hw
    exact hSc_sub_IXp1 c hc (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb).2
  have hSp1_sub_Sp : S_p1 ⊆ S_p := fun w hw => by
    obtain ⟨c, hc, hfb⟩ := (hSp1_char w).mp hw
    exact (hSp_char w).mpr ⟨c, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hc).1; omega,
      (Finset.mem_Icc.mp hc).2⟩, hfb⟩
  have hrp1_lt_Sp1 : ∀ w ∈ S_p1, r_p1 < w := fun w hw => by
    have := (hSp1_sub_IXp1 hw).1; have := hrp1_Sp1.2; omega
  have hSp_split : ∀ w, w ∈ S_p ↔ w = r_p1 ∨ w ∈ S_p1 := by
    intro w
    rw [hSp_char, hSp1_char]
    constructor
    · rintro ⟨c, hc, hfb⟩
      have hc_b := Finset.mem_Icc.mp hc
      rcases eq_or_lt_of_le hc_b.1 with hcp1 | hlt_c
      · rw [← hcp1] at hfb
        change Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp Sp1 = some w at hfb
        rw [hfb_rp1] at hfb; injection hfb with heq; exact Or.inl heq.symm
      · exact Or.inr ⟨c, Finset.mem_Icc.mpr ⟨by omega, hc_b.2⟩, hfb⟩
    · rintro (rfl | ⟨c, hc, hfb⟩)
      · exact ⟨p + 1, Finset.mem_Icc.mpr ⟨le_rfl, hp1_len⟩, hfb_rp1⟩
      · exact ⟨c, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hc).1; omega,
          (Finset.mem_Icc.mp hc).2⟩, hfb⟩
  obtain ⟨hLCA_Bp_Sp, hTp_bst, _, hGp_bst, hGp_keys⟩ :=
    Solution.BucketB3PostEscape.Internal57.summary_bst_and_keys_of_blockBST
      (@w_fact_3_3) hValid ℓ X hX hp1 hp_le_K1 hBp_bst hBp_keys
  set Tp := preorderSummaryBST Bp (subs.drop p) 1
  set Tp1 := preorderSummaryBST Bp1 (subs.drop (p + 1)) 1
  have hTp_mem : ∀ w, w ∈ Tp ↔ w ∈ S_p := by
    intro w
    have h1 := (w_fact_3_3 Bp S_p hBp_bst hLCA_Bp_Sp).1.2 w
    change w ∈ Tp ↔ w ∈ Bp ∧ w ∈ S_p at h1
    rw [h1]
    refine ⟨And.right, fun hw => ⟨?_, hw⟩⟩
    obtain ⟨c, _, hfb⟩ := (hSp_char w).mp hw
    exact (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb).1
  have hTp_min : Tp.minKey? = some r_p1 := by
    rw [Solution.BucketB3PostEscape.Internal57.minKey?_mem_and_le hTp_bst]
    refine ⟨(hTp_mem r_p1).mpr ((hSp_split r_p1).mpr (Or.inl rfl)), fun v hv => ?_⟩
    rcases (hSp_split v).mp ((hTp_mem v).mp hv) with rfl | hv_Sp1
    · exact le_rfl
    · exact le_of_lt (hrp1_lt_Sp1 v hv_Sp1)
  have hTp_ne : Tp ≠ .nil := by
    intro hnil; rw [hnil] at hTp_min; simp [BinaryTree.minKey?] at hTp_min
  have hLCA_Tp_Sp1 : IsLCAClosed Tp S_p1 := by
    intro x _ y _ hx hy z hlca
    have hz_Tp := Solution.BucketB3PostEscape.Internal57.lcaBST_mem Tp x y z hlca
    obtain ⟨hmin_z, _⟩ := Solution.BucketB3PostEscape.Internal57.lcaBST_between Tp x y z hlca
    have := hrp1_lt_Sp1 x hx; have := hrp1_lt_Sp1 y hy
    rcases (hSp_split z).mp ((hTp_mem z).mp hz_Tp) with rfl | hz_Sp1
    · omega
    · exact hz_Sp1
  have hTp1_eq_Tp : Tp1 = restrictTree Tp S_p1 := by
    have h1 : Tp1 = restrictTree Bp S_p1 := by
      change restrictTree Bp1 S_p1 = restrictTree Bp S_p1
      rw [hBp1_eq]
      exact Solution.BucketB3PostEscape.Internal57.restrictTree_restrictTree_of_subset
        (@w_fact_3_3) hBp_bst
        (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _) hSp1_sub_IXp1
    have h2 : restrictTree Tp S_p1 = restrictTree Bp S_p1 :=
      Solution.BucketB3PostEscape.Internal57.restrictTree_restrictTree_of_subset
        (@w_fact_3_3) hBp_bst hLCA_Bp_Sp hSp1_sub_Sp
    exact h1.trans h2.symm
  have hsp_restrict : restrictTree (spliceMin Tp) S_p1 = restrictTree Tp S_p1 :=
    ((w_fact_3_3 Tp S_p1 hTp_bst hLCA_Tp_Sp1).2.2 hTp_ne).1.2 r_p1 hTp_min |>.2
      (fun h => lt_irrefl r_p1 (hrp1_lt_Sp1 r_p1 h))
  have hsp_self : restrictTree (spliceMin Tp) S_p1 = spliceMin Tp := by
    apply Solution.BucketB3PostEscape.Internal57.restrictTree_eq_self_of_forall_mem
    intro w hw
    have hw_kf : w ∈ (keyFinset Tp).erase r_p1 :=
      (Solution.BucketB3PostEscape.Internal57.spliceMin_spec hTp_bst hTp_min).2 ▸
        (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _ w).mp hw
    obtain ⟨hw_ne, hw_Tp_kf⟩ := Finset.mem_erase.mp hw_kf
    have hw_Sp := (hTp_mem w).mp
      ((Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset Tp w).mpr hw_Tp_kf)
    rcases (hSp_split w).mp hw_Sp with rfl | hw_Sp1
    · exact absurd rfl hw_ne
    · exact hw_Sp1
  set Gp := phaseSummaryBST P proc chain (ℓ.val + 1) X p tBridge
  set Gp1 := phaseSummaryBST P proc chain (ℓ.val + 1) X (p + 1) tBridge
  have hGp_eq : Gp = Tp.map (subblockIndex1 subs) :=
    Solution.BucketB3PostEscape.Internal57.phaseSummaryBST_eq proc chain ℓ X p tBridge
  have hGp1_eq : Gp1 = Tp1.map (subblockIndex1 subs) :=
    Solution.BucketB3PostEscape.Internal57.phaseSummaryBST_eq proc chain ℓ X (p + 1) tBridge
  have hGp1_sp : Gp1 = spliceMin Gp := by
    rw [hGp1_eq, hGp_eq, hTp1_eq_Tp.trans (hsp_restrict.symm.trans hsp_self),
        Solution.BucketB3PostEscape.Internal57.spliceMin_map]
  rw [← hGp_eq] at hGp_bst hGp_keys
  have hGp_min : Gp.minKey? = some (p + 1) := by
    rw [Solution.BucketB3PostEscape.Internal57.minKey?_mem_and_le hGp_bst]
    refine ⟨?_, ?_⟩
    · rw [Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset, hGp_keys, Finset.mem_Icc]
      exact ⟨le_rfl, hp1_len⟩
    · intro v hv
      rw [Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset, hGp_keys,
          Finset.mem_Icc] at hv
      exact hv.1
  have hGp_ne : Gp ≠ .nil := by
    intro hnil; rw [hnil] at hGp_min; simp [BinaryTree.minKey?] at hGp_min
  set S_ge : Set ℕ := {c : ℕ | p + 2 ≤ c}
  have hLCA_Sge : IsLCAClosed Gp S_ge := by
    intro x _ y _ hx hy z hlca
    obtain ⟨hmin_z, _⟩ := Solution.BucketB3PostEscape.Internal57.lcaBST_between Gp x y z hlca
    change p + 2 ≤ x at hx; change p + 2 ≤ y at hy; change p + 2 ≤ z
    omega
  have h1 : restrictTree (spliceMin Gp) S_ge = restrictTree Gp S_ge :=
    ((w_fact_3_3 Gp S_ge hGp_bst hLCA_Sge).2.2 hGp_ne).1.2 (p + 1) hGp_min |>.2 (by
      change ¬ (p + 2 ≤ p + 1); omega)
  have h2 : restrictTree (spliceMin Gp) S_ge = spliceMin Gp := by
    apply Solution.BucketB3PostEscape.Internal57.restrictTree_eq_self_of_forall_mem
    intro w hw
    have hw_kf : w ∈ (keyFinset Gp).erase (p + 1) :=
      (Solution.BucketB3PostEscape.Internal57.spliceMin_spec hGp_bst hGp_min).2 ▸
        (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _ w).mp hw
    obtain ⟨hw_ne, hw_Gp⟩ := Finset.mem_erase.mp hw_kf
    rw [hGp_keys, Finset.mem_Icc] at hw_Gp
    change p + 2 ≤ w; omega
  rw [hGp1_sp, ← h2, h1]

/-- **Lemma 5.11** (`lem:b3-quotient`, `main_v4.tex`):
Full block-root summary BST theorem including the exact single-rotation equality in Part (2)
and the exact restriction `G_{p+1}(tBridge) = restrictTree (G_p(tBridge)) {c | p + 2 ≤ c}` in
Part (3). -/
theorem lem_5_11_b3_quotient_v4 (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P)
    (ℓ : Fin M) (X : IntervalBlock) (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc) :
    let chain := scaleTreePartitionChain T P M
    let ℓ_val := ℓ.val + 1
    let subs := childSubblocks (chain ℓ.succ) X
    let K_X := subs.length
    2 ≤ K_X ∧
    (∀ p ∈ Finset.Icc 1 (K_X - 1),
      let tStart := proc.popStepIdx (subblock1 subs p).lo
      let tEnd := if p + 1 ≤ K_X then proc.popStepIdx (subblock1 subs (p + 1)).lo
                  else proc.steps.length
      tStart ≤ tauEmpty proc (subblock1 subs p) ∧
      tauEmpty proc (subblock1 subs p) ≤ tEnd ∧
      (∀ τ ∈ Finset.Icc tStart tEnd,
        let G := phaseSummaryBST P proc chain ℓ_val X p τ
        G.IsBST ∧ keyFinset G = Finset.Icc (p + 1) K_X) ∧
      (∀ τ₁ τ₂ : ℕ, tStart ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ tEnd →
        RightRotReachable
          (phaseSummaryBST P proc chain ℓ_val X p τ₁)
          (phaseSummaryBST P proc chain ℓ_val X p τ₂)) ∧
      (∀ e ∈ vXp P proc chain ℓ_val X p,
        let b := subblockIndex1 subs e.x
        let q := subblockIndex1 subs e.y
        let Bp := phaseBlockBST P proc chain ℓ_val X p e.stepIdx
        let Gs := phaseSummaryBST P proc chain ℓ_val X p e.stepIdx
        let GsNext := phaseSummaryBST P proc chain ℓ_val X p (e.stepIdx + 1)
        p + 1 ≤ b ∧ b < q ∧ q ≤ K_X ∧
        b ∈ leftSpine Gs ∧ q ∈ leftSpine Gs ∧
        IsRightRotEdge Gs b q ∧
        (preorderSummaryBST (rotateRightEdge Bp e.x e.y) (subs.drop p) 1).map
          (subblockIndex1 subs) = rotateRightEdge Gs b q ∧
        RightRotReachable (rotateRightEdge Gs b q) GsNext)) ∧
    ((∀ p ∈ Finset.Icc 1 (K_X - 2),
        let tBridge := proc.popStepIdx (subblock1 subs (p + 1)).lo
        RightRotReachable
          (topEmbedPhase p (phaseSummaryBST P proc chain ℓ_val X p tBridge))
          (topEmbedPhase (p + 1) (phaseSummaryBST P proc chain ℓ_val X (p + 1) tBridge))) ∧
     (∀ p ∈ Finset.Icc 1 (K_X - 1), ∀ (Δ' k : ℕ) (G : BinaryTree ℕ)
        (traj : List (RightCascadeTrajStep ℕ)),
        G.IsBST → keyFinset G = Finset.Icc (p + 1) K_X →
        ValidRightCascadeTraj Δ' k G traj →
        (topEmbedPhase p G).IsBST ∧
        keyFinset (topEmbedPhase p G) = Finset.Icc 2 K_X ∧
        ValidRightCascadeTraj Δ' k (topEmbedPhase p G) traj ∧
        traj.foldl RightCascadeTrajStep.step (topEmbedPhase p G) =
          topEmbedPhase p (traj.foldl RightCascadeTrajStep.step G))) ∧
    (∀ p ∈ Finset.Icc 1 (K_X - 2),
      let tBridge := proc.popStepIdx (subblock1 subs (p + 1)).lo
      phaseSummaryBST P proc chain ℓ_val X (p + 1) tBridge =
        restrictTree (phaseSummaryBST P proc chain ℓ_val X p tBridge) {c : ℕ | p + 2 ≤ c}) := by
  dsimp only
  obtain ⟨hK2, hphase, hcat⟩ := w_lem_5_11 P r M T hValid proc ℓ X hX
  refine ⟨hK2, ?_, hcat, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hphase p hp
    refine ⟨h1, h2, h3, h4, fun e he => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h5 e he
    have hp_b := Finset.mem_Icc.mp hp
    exact ⟨a1, a2, a3, a4, a5, a6, vXp_single_rot_eq hValid proc ℓ X hX hp_b.1 hp_b.2 he, a7⟩
  · intro p hp
    exact phase_bridge_restrict_eq hValid proc ℓ X hX hp


/-! ## 6. Lemma 5.12: Spine Runs and All-Gaps Witness Bound (`lem_5_12_b3_gaps_v4`) -/

private theorem sum_toFinset_eq_map_sum {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ {xs : List α}, xs.Nodup → ∑ x ∈ xs.toFinset, f x = (xs.map f).sum
  | [], _ => by simp
  | x :: xs, hnd => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    rw [Finset.sum_insert (mt List.mem_toFinset.mp hx_not), sum_toFinset_eq_map_sum f hnd_xs]

private theorem pairwise_hi_lt_lo_nodup :
    ∀ {bs : List IntervalBlock}, (∀ B ∈ bs, B.lo ≤ B.hi) →
      bs.Pairwise (fun B₁ B₂ => B₁.hi < B₂.lo) → bs.Nodup
  | [], _, _ => .nil
  | B :: rest, hle, hpw => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    refine List.nodup_cons.mpr ⟨fun hmem => ?_,
      pairwise_hi_lt_lo_nodup (fun B' hB' => hle B' (List.mem_cons_of_mem _ hB')) htail⟩
    have := hhead B hmem; have := hle B List.mem_cons_self; omega

private theorem leadExitSet_sub_vXp {M P : ℕ} (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p : ℕ) :
    leadExitSet P proc chain ℓ X p ⊆ vXp P proc chain ℓ X p := by
  intro e he
  unfold leadExitSet at he
  split_ifs at he with h
  · obtain ⟨_, _, he'⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he').1).1
  · simp at he

private theorem maxKey?_eq_some_ge {t : BinaryTree ℕ} (ht : t.IsBST) {u : ℕ} (hu : u ∈ t) :
    ∃ m : ℕ, t.maxKey? = some m ∧ m ∈ t ∧ ∀ v ∈ t, v ≤ m := by
  induction t generalizing u with
  | nil => cases hu
  | node k l r _ ihr =>
    obtain ⟨_, hr_bst, hlt, hgt⟩ :=
      (Solution.BucketB3PostEscape.Internal57.isBST_node_iff k l r).mp ht
    cases r with
    | nil =>
      refine ⟨k, rfl, .here, fun v hv => ?_⟩
      rcases BinaryTree.mem_node_iff.mp hv with rfl | hvl | hvr
      · exact le_rfl
      · exact le_of_lt (hlt v hvl)
      · cases hvr
    | node rk rl rr =>
      obtain ⟨m, hm_eq, hm_mem, hm_max⟩ := ihr hr_bst .here
      refine ⟨m, by
        rw [BinaryTree.maxKey?, hm_eq], .right hm_mem, fun v hv => ?_⟩
      have hkm : k < m := hgt m hm_mem
      rcases BinaryTree.mem_node_iff.mp hv with rfl | hvl | hvr
      · exact le_of_lt hkm
      · exact le_of_lt (lt_trans (hlt v hvl) hkm)
      · exact hm_max v hvr

private theorem mem_subtreeAtKey_of_mem_left {t : BinaryTree ℕ} (ht : t.IsBST)
    {u v : ℕ} (hu : u ∈ leftSpine t) (hv : v ∈ leftSpine t) (huv : u ≤ v) :
    ∀ w ∈ subtreeAtKey t u, w ∈ subtreeAtKey t v := by
  induction t with
  | nil => simp [leftSpine] at hu
  | node k l r ihl _ =>
    obtain ⟨hl_bst, _, hlt, _⟩ :=
      (Solution.BucketB3PostEscape.Internal57.isBST_node_iff k l r).mp ht
    simp only [leftSpine, List.mem_append, List.mem_singleton] at hu hv
    rcases hv with hvl | rfl
    · have hvk : v < k := hlt v (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hvl)
      have huk : u < k := lt_of_le_of_lt huv hvk
      have hul : u ∈ leftSpine l := by
        rcases hu with h | rfl
        · exact h
        · omega
      simp only [subtreeAtKey, huk, hvk, ↓reduceIte]
      exact ihl hl_bst hul hvl
    · rcases hu with hul | rfl
      · have huv_lt : u < v := hlt u (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hul)
        simp only [subtreeAtKey, lt_irrefl, huv_lt, ↓reduceIte]
        intro w hw
        exact .left (Solution.BucketB3PostEscape.Internal57.mem_of_mem_subtreeAtKey hw)
      · exact fun _ h => h

private theorem self_mem_subtreeAtKey_v4 {t : BinaryTree ℕ} (ht : t.IsBST) {u : ℕ} (hu : u ∈ t) :
    u ∈ subtreeAtKey t u := by
  induction t with
  | nil => cases hu
  | node k l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ :=
      (Solution.BucketB3PostEscape.Internal57.isBST_node_iff k l r).mp ht
    rcases BinaryTree.mem_node_iff.mp hu with rfl | h | h
    · simp only [subtreeAtKey, lt_irrefl, ↓reduceIte]; exact .here
    · simp only [subtreeAtKey, hlt u h, ↓reduceIte]; exact ihl hl h
    · have hku := hgt u h
      simp only [subtreeAtKey, show ¬ u < k from by omega, hku, ↓reduceIte]; exact ihr hr h

private theorem rightReach_leftSpine_mono {t : BinaryTree ℕ} (ht : t.IsBST)
    {u v : ℕ} (hu : u ∈ leftSpine t) (hv : v ∈ leftSpine t) (huv : u ≤ v) :
    rightReach t u ≤ rightReach t v := by
  have hu_mem := Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hu
  have hv_mem := Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hv
  have hsub_u_bst := Solution.BucketB3PostEscape.Internal57.subtreeAtKey_isBST ht u
  have hsub_v_bst := Solution.BucketB3PostEscape.Internal57.subtreeAtKey_isBST ht v
  have hu_in_su : u ∈ subtreeAtKey t u := self_mem_subtreeAtKey_v4 ht hu_mem
  have hv_in_sv : v ∈ subtreeAtKey t v := self_mem_subtreeAtKey_v4 ht hv_mem
  obtain ⟨mu, hmu_eq, hmu_mem, _⟩ := maxKey?_eq_some_ge hsub_u_bst hu_in_su
  obtain ⟨mv, hmv_eq, _, hmv_max⟩ := maxKey?_eq_some_ge hsub_v_bst hv_in_sv
  unfold rightReach
  rw [hmu_eq, hmv_eq]
  exact hmv_max mu (mem_subtreeAtKey_of_mem_left ht hu hv huv mu hmu_mem)

private theorem firstInBlock?_leftSpine_lt_hi {B : BinaryTree ℕ} (hB : B.IsBST)
    {C : IntervalBlock} {v z : ℕ}
    (hfb : Solution.BucketB3PostEscape.Internal57.firstInBlock? B C = some v)
    (hz : z ∈ leftSpine B) (hvz : v < z) :
    C.hi < z := by
  have hv_C := (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb).2
  change C.lo ≤ v ∧ v ≤ C.hi at hv_C
  induction B with
  | nil => simp [leftSpine] at hz
  | node k l r ihl _ =>
    obtain ⟨hl_bst, _, hlt, _⟩ :=
      (Solution.BucketB3PostEscape.Internal57.isBST_node_iff k l r).mp hB
    simp only [leftSpine, List.mem_append, List.mem_singleton] at hz
    rcases hz with hzl | rfl
    · have hzk : z < k := hlt z (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hzl)
      have hvk : v < k := lt_trans hvz hzk
      have hnot_lt : ¬ k < C.lo := by omega
      have hnot_in : ¬ (C.lo ≤ k ∧ k ≤ C.hi) := by
        intro hin
        simp only [Solution.BucketB3PostEscape.Internal57.firstInBlock?, hin] at hfb
        injection hfb with heq; omega
      simp only [Solution.BucketB3PostEscape.Internal57.firstInBlock?, hnot_in, hnot_lt,
        ↓reduceIte] at hfb
      exact ihl hl_bst hfb hzl
    · by_contra hle
      have hin : C.lo ≤ z ∧ z ≤ C.hi := ⟨by omega, by omega⟩
      simp only [Solution.BucketB3PostEscape.Internal57.firstInBlock?, hin] at hfb
      injection hfb with heq; omega

private theorem mem_leftSpine_of_restrictTree_ge {α : Type} [LinearOrder α]
    {t : BinaryTree α} {S : Set α} (ht : t.IsBST) (hLCA : IsLCAClosed t S)
    {x y : α} (hx_ls : x ∈ leftSpine t) (hxS : x ∈ S)
    (hy_ls : y ∈ leftSpine (restrictTree t S)) (hxy : x ≤ y) :
    y ∈ leftSpine t := by
  induction t with
  | nil => simp [leftSpine] at hx_ls
  | node u A B ihA _ =>
    obtain ⟨hl_bst, _, hlt, hgt⟩ :=
      (Solution.BucketB3PostEscape.Internal57.isBST_node_iff u A B).mp ht
    obtain ⟨hLCA_A, _⟩ :=
      Solution.BucketB3PostEscape.Internal57.isLCAClosed_children ht hLCA
    simp only [leftSpine, List.mem_append, List.mem_singleton] at hx_ls
    by_cases hu : u ∈ S
    · simp only [restrictTree, hu, ↓reduceIte, leftSpine, List.mem_append,
        List.mem_singleton] at hy_ls
      simp only [leftSpine, List.mem_append, List.mem_singleton]
      rcases hy_ls with hyA | rfl
      · have hy_in_A : y ∈ A := by
          have := Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hyA
          exact ((w_fact_3_3 A S hl_bst hLCA_A).1.2 y).mp this |>.1
        have hyu : y < u := hlt y hy_in_A
        have hxA : x ∈ leftSpine A := by
          rcases hx_ls with h | rfl
          · exact h
          · exact absurd (lt_of_le_of_lt hxy hyu) (lt_irrefl _)
        exact Or.inl (ihA hl_bst hLCA_A hxA hyA)
      · exact Or.inr rfl
    · have hxA : x ∈ leftSpine A := by
        rcases hx_ls with h | rfl
        · exact h
        · exact absurd hxS hu
      have hnotB : ¬ ∃ b ∈ B, b ∈ S := by
        rintro ⟨b, hb, hbS⟩
        have hx_in_A := Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hxA
        have hxu : x < u := hlt x hx_in_A
        have hub : u < b := hgt b hb
        have hlca : lcaBST (.node u A B) x b = some u := by
          simp [lcaBST, show ¬ (x < u ∧ b < u) from fun h => lt_asymm hub h.2,
                show ¬ (u < x ∧ u < b) from fun h => lt_asymm hxu h.1]
        exact hu (hLCA x (.left hx_in_A) b (.right hb) hxS hbS u hlca)
      simp only [restrictTree, hu, hnotB, ↓reduceIte] at hy_ls
      simp only [leftSpine, List.mem_append, List.mem_singleton]
      exact Or.inl (ihA hl_bst hLCA_A hxA hy_ls)

private theorem mem_leftSpine_rotateRightEdge_ne {α : Type} [LinearOrder α]
    (t : BinaryTree α) (x y z : α) (hz : z ∈ leftSpine t) (hne : z ≠ y) :
    z ∈ leftSpine (rotateRightEdge t x y) := by
  induction t with
  | nil => simp [leftSpine] at hz
  | node k l r ihl _ =>
    simp only [leftSpine, List.mem_append, List.mem_singleton] at hz
    unfold rotateRightEdge
    split_ifs with h1 h2
    · simp only [leftSpine, List.mem_append, List.mem_singleton]
      rcases hz with hzl | rfl
      · exact Or.inl (ihl hzl)
      · exact Or.inr rfl
    · simp only [leftSpine, List.mem_append, List.mem_singleton]
      exact hz
    · have hky : k = y := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
      cases l with
      | nil =>
        simp only [leftSpine, List.mem_append, List.mem_singleton]
        exact hz
      | node lx A B =>
        by_cases hlx : lx = x
        · subst hlx
          simp only [↓reduceIte, leftSpine, List.mem_append, List.mem_singleton] at hz ⊢
          rcases hz with (h | rfl) | rfl
          · exact Or.inl h
          · exact Or.inr rfl
          · exact absurd hky hne
        · simp only [hlx, ↓reduceIte, leftSpine, List.mem_append, List.mem_singleton] at hz ⊢
          exact hz

private theorem mem_leftSpine_of_rotateRightEdge {α : Type} [LinearOrder α]
    (t : BinaryTree α) (ht : t.IsBST) (x y z : α)
    (hz : z ∈ leftSpine (rotateRightEdge t x y)) :
    z ∈ leftSpine t := by
  induction t with
  | nil => simp [rotateRightEdge, leftSpine] at hz
  | node k l r ihl _ =>
    obtain ⟨hl_bst, _, _, _⟩ :=
      (Solution.BucketB3PostEscape.Internal57.isBST_node_iff k l r).mp ht
    unfold rotateRightEdge at hz
    split_ifs at hz with h1 h2
    · simp only [leftSpine, List.mem_append, List.mem_singleton] at hz ⊢
      rcases hz with h | rfl
      · exact Or.inl (ihl hl_bst h)
      · exact Or.inr rfl
    · exact hz
    · cases l with
      | nil => exact hz
      | node lx A B =>
        by_cases hlx : lx = x
        · subst hlx
          simp only [↓reduceIte, leftSpine, List.mem_append, List.mem_singleton] at hz ⊢
          rcases hz with h | rfl
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
        · simp only [hlx, ↓reduceIte] at hz
          exact hz

private theorem restrictTree_node_left_congr {α : Type} (k : α) {L₁ L₂ R : BinaryTree α}
    (S : Set α) (hL : restrictTree L₁ S = restrictTree L₂ S) :
    restrictTree (.node k L₁ R) S = restrictTree (.node k L₂ R) S := by
  simp [restrictTree, hL]

private theorem restrictTree_node_drop_left {α : Type} (w : α) (Aw R : BinaryTree α)
    (S : Set α) (hw : w ∉ S) (hAw : ∀ a ∈ Aw, a ∉ S) :
    restrictTree (.node w Aw R) S = restrictTree R S := by
  have hAw_nil : restrictTree Aw S = .nil :=
    (Solution.BucketB3PostEscape.Internal57.restrictTree_eq_nil_iff Aw S).mpr hAw
  simp only [restrictTree, hw, ↓reduceIte]
  split_ifs with hR
  · rfl
  · rw [hAw_nil]
    exact ((Solution.BucketB3PostEscape.Internal57.restrictTree_eq_nil_iff R S).mpr
      (fun b hb hbS => hR ⟨b, hb, hbS⟩)).symm

private theorem restrictTree_push_left (insFn : ℕ → ℕ) (U : Finset ℕ) (S : Set ℕ) {w : ℕ}
    (hw : w ∈ U) (hmin : ∀ y ∈ U, y ≠ w →
      Solution.BucketB3PostEscape.Internal57.cartLt insFn w y)
    (hw_lt_S : ∀ u ∈ S, w < u)
    (hi : Option ℕ) (hw_hi : hi.elim True (w < ·))
    (L : BinaryTree ℕ) (hL_bst : L.IsBST) (hdisj : Disjoint (keyFinset L) U)
    (hL_bounds : ∀ z ∈ L, w < z ∧ hi.elim True (z < ·)) :
    restrictTree (fillCartesianSlots insFn U none hi L) S =
      restrictTree (fillCartesianSlots insFn (U.erase w) (some w) hi L) S := by
  have hw_not_S : w ∉ S := fun h => lt_irrefl w (hw_lt_S w h)
  induction L generalizing hi with
  | nil =>
    simp only [fillCartesianSlots]
    have hw_slot : w ∈ Solution.BucketB3PostEscape.Internal57.slotSet U none hi :=
      (Solution.BucketB3PostEscape.Internal57.mem_slotSet_iff U none hi w).mpr ⟨hw, trivial, hw_hi⟩
    have hmin_slot : ∀ y ∈ Solution.BucketB3PostEscape.Internal57.slotSet U none hi, y ≠ w →
        Solution.BucketB3PostEscape.Internal57.cartLt insFn w y := fun y hy hne =>
      hmin y ((Solution.BucketB3PostEscape.Internal57.mem_slotSet_iff U none hi y).mp hy).1 hne
    have hstep := Solution.BucketB3PostEscape.Internal57.cartesianBSTWith_step_of_min insFn
      (Solution.BucketB3PostEscape.Internal57.slotSet U none hi) w hw_slot hmin_slot
    have hL_set : (Solution.BucketB3PostEscape.Internal57.slotSet U none hi).filter (· < w) =
        Solution.BucketB3PostEscape.Internal57.slotSet (U.erase w) none (some w) := by
      ext u
      simp only [Finset.mem_filter, Solution.BucketB3PostEscape.Internal57.mem_slotSet_iff,
        Finset.mem_erase, Solution.BucketB3PostEscape.Internal57.inSlot, Option.elim, true_and]
      constructor
      · rintro ⟨⟨hu, _⟩, huw⟩; exact ⟨⟨ne_of_lt huw, hu⟩, huw⟩
      · rintro ⟨⟨_, hu⟩, huw⟩
        refine ⟨⟨hu, ?_⟩, huw⟩
        cases hi with
        | none => trivial
        | some b => exact lt_trans huw hw_hi
    have hR_set : (Solution.BucketB3PostEscape.Internal57.slotSet U none hi).filter (w < ·) =
        Solution.BucketB3PostEscape.Internal57.slotSet (U.erase w) (some w) hi := by
      ext u
      rw [Finset.mem_filter, Solution.BucketB3PostEscape.Internal57.mem_slotSet_iff,
          Solution.BucketB3PostEscape.Internal57.mem_slotSet_iff, Finset.mem_erase]
      simp only [Solution.BucketB3PostEscape.Internal57.inSlot, Option.elim, true_and]
      exact ⟨fun ⟨⟨hu, hhi⟩, hwu⟩ => ⟨⟨ne_of_gt hwu, hu⟩, hwu, hhi⟩,
             fun ⟨⟨_, hu⟩, hwu, hhi⟩ => ⟨⟨hu, hhi⟩, hwu⟩⟩
    change restrictTree (cartesianBSTWith insFn
        (Solution.BucketB3PostEscape.Internal57.slotSet U none hi)) S =
      restrictTree (cartesianBSTWith insFn
        (Solution.BucketB3PostEscape.Internal57.slotSet (U.erase w) (some w) hi)) S
    rw [hstep, hL_set, hR_set]
    apply restrictTree_node_drop_left w _ _ S hw_not_S
    intro a ha haS
    have ha_kf : a ∈ Solution.BucketB3PostEscape.Internal57.slotSet (U.erase w) none (some w) := by
      have hk := (Solution.BucketB3PostEscape.Internal57.cartesianBSTWith_isBST_and_keys insFn
        (Solution.BucketB3PostEscape.Internal57.slotSet (U.erase w) none (some w))).2
      rw [← hk]
      exact (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _ a).mp ha
    have haw : a < w :=
      ((Solution.BucketB3PostEscape.Internal57.mem_slotSet_iff _ none (some w) a).mp ha_kf).2.2
    exact lt_asymm haw (hw_lt_S a haS)
  | node k Ll Lr ihl _ =>
    obtain ⟨hLl_bst, _, hlt, _⟩ :=
      (Solution.BucketB3PostEscape.Internal57.isBST_node_iff k Ll Lr).mp hL_bst
    have hwk : w < k := (hL_bounds k .here).1
    have hdisj_l : Disjoint (keyFinset Ll) U :=
      Finset.disjoint_of_subset_left
        (fun z hz => Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)) hdisj
    have hLr_eq : fillCartesianSlots insFn U (some k) hi Lr =
        fillCartesianSlots insFn (U.erase w) (some k) hi Lr :=
      (Solution.BucketB3PostEscape.Internal57.fillCartesianSlots_erase_of_lt insFn U hwk hi
        (fun z hz => (hL_bounds z (.right hz)).1)).symm
    simp only [fillCartesianSlots]
    rw [hLr_eq]
    exact restrictTree_node_left_congr k S
      (ihl (some k) hwk hLl_bst hdisj_l (fun z hz => ⟨(hL_bounds z (.left hz)).1, hlt z hz⟩))

private theorem restrictTree_push_modifyLeftAt (insFn : ℕ → ℕ) (U : Finset ℕ) (S : Set ℕ) {w b : ℕ}
    (hw : w ∈ U) (hmin : ∀ y ∈ U, y ≠ w →
      Solution.BucketB3PostEscape.Internal57.cartLt insFn w y)
    (hw_lt_S : ∀ u ∈ S, w < u)
    (hi : Option ℕ) {t : BinaryTree ℕ}
    (ht : t.IsBST) (hdisj : Disjoint (keyFinset t) U)
    (hb : b ∈ leftSpine t) (hbounds : ∀ z ∈ t, w < z ∧ hi.elim True (z < ·)) :
    restrictTree (fillCartesianSlots insFn U none hi t) S =
      restrictTree (fillCartesianSlots insFn (U.erase w) none hi
        (modifyLeftAt t b (fun L1 => .node w .nil L1))) S := by
  have hw_not_S : w ∉ S := fun h => lt_irrefl w (hw_lt_S w h)
  induction t generalizing hi with
  | nil => simp [leftSpine] at hb
  | node k l r ihl _ =>
    obtain ⟨hl_bst, _, hlt, _⟩ :=
      (Solution.BucketB3PostEscape.Internal57.isBST_node_iff k l r).mp ht
    have hwk : w < k := (hbounds k .here).1
    have hdisj_l : Disjoint (keyFinset l) U :=
      Finset.disjoint_of_subset_left
        (fun z hz => Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)) hdisj
    have hr_eq : fillCartesianSlots insFn U (some k) hi r =
        fillCartesianSlots insFn (U.erase w) (some k) hi r :=
      (Solution.BucketB3PostEscape.Internal57.fillCartesianSlots_erase_of_lt insFn U hwk hi
        (fun z hz => (hbounds z (.right hz)).1)).symm
    simp only [leftSpine, List.mem_append, List.mem_singleton] at hb
    rcases hb with hbl | rfl
    · have hbk : b < k := hlt b (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hbl)
      simp only [modifyLeftAt, hbk, ↓reduceIte, fillCartesianSlots]
      rw [hr_eq]
      exact restrictTree_node_left_congr k S
        (ihl (some k) hl_bst hdisj_l hbl (fun z hz => ⟨(hbounds z (.left hz)).1, hlt z hz⟩))
    · simp only [modifyLeftAt, lt_irrefl, ↓reduceIte, fillCartesianSlots]
      rw [hr_eq]
      apply restrictTree_node_left_congr b S
      have hdrop : restrictTree
          (.node w (cartesianBSTWith insFn
              (Solution.BucketB3PostEscape.Internal57.slotSet (U.erase w) none (some w)))
            (fillCartesianSlots insFn (U.erase w) (some w) (some b) l)) S =
          restrictTree (fillCartesianSlots insFn (U.erase w) (some w) (some b) l) S := by
        apply restrictTree_node_drop_left w _ _ S hw_not_S
        intro a ha haS
        have ha_kf : a ∈ Solution.BucketB3PostEscape.Internal57.slotSet (U.erase w) none (some w) := by
          have hk := (Solution.BucketB3PostEscape.Internal57.cartesianBSTWith_isBST_and_keys insFn
            (Solution.BucketB3PostEscape.Internal57.slotSet (U.erase w) none (some w))).2
          rw [← hk]
          exact (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _ a).mp ha
        have haw : a < w :=
          ((Solution.BucketB3PostEscape.Internal57.mem_slotSet_iff _ none (some w) a).mp ha_kf).2.2
        exact lt_asymm haw (hw_lt_S a haS)
      exact (restrictTree_push_left insFn U S hw hmin hw_lt_S (some b) hwk l hl_bst hdisj_l
        (fun z hz => ⟨(hbounds z (.left hz)).1, hlt z hz⟩)).trans hdrop.symm

private theorem summary_singleRot_evict
    {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) (ℓ : Fin M) (X : IntervalBlock)
    (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc)
    {p : ℕ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1)
    {B : BinaryTree ℕ} (hB : B.IsBST)
    (hB_keys : keyFinset B =
      Finset.Icc ((subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p).hi + 1)
        X.hi)
    {u v c : ℕ} (huv : u < v) (hedge : IsRightRotEdge B u v)
    (hc_in : c ∈ leftSpine
      ((preorderSummaryBST B ((childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).drop p) 1).map
        (subblockIndex1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X))))
    (hc_out : c ∉ leftSpine
      ((preorderSummaryBST (rotateRightEdge B u v)
        ((childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).drop p) 1).map
        (subblockIndex1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X)))) :
    let subs := childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X
    let c' := subblockIndex1 subs u
    p + 1 ≤ c' ∧ c' < c ∧
    u ∈ (subblock1 subs c').toFinset ∧
    v ∈ (subblock1 subs c).toFinset ∧
    Solution.BucketB3PostEscape.Internal57.firstInBlock? B (subblock1 subs c) = some v := by
  dsimp only
  have hK2 := Solution.BucketB3PostEscape.Internal57.validScaleTree_K_X_ge_two hValid ℓ X hX
  obtain ⟨_, _, _, _, hsub_c, hlt_idx, _, _, _, hcov_X⟩ :=
    Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
  have hB' : (rotateRightEdge B u v).IsBST :=
    Solution.BucketB3PostEscape.Internal57.rotateRightEdge_isBST hB u v
  have hB'_keys : keyFinset (rotateRightEdge B u v) =
      Finset.Icc ((subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p).hi + 1)
        X.hi := by
    rw [Solution.BucketB3PostEscape.Internal57.keyFinset_rotateRightEdge, hB_keys]
  obtain ⟨hLCA_B, hT_bst, hmono_B, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.summary_bst_and_keys_of_blockBST
      (@w_fact_3_3) hValid ℓ X hX hp1 hp2 hB hB_keys
  obtain ⟨hLCA_B', _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.summary_bst_and_keys_of_blockBST
      (@w_fact_3_3) hValid ℓ X hX hp1 hp2 hB' hB'_keys
  set subs := childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X
  have hp_len : p ≤ subs.length := by omega
  obtain ⟨_, _, hX_Splo, hSplo_hi, _, _⟩ := hsub_c p (Finset.mem_Icc.mpr ⟨hp1, hp_len⟩)
  set Sp := subblock1 subs p
  set remBlocks := subs.drop p
  set f := subblockIndex1 subs
  set B' := rotateRightEdge B u v
  obtain ⟨hu_in_B, hv_in_B⟩ :=
    Solution.BucketB3PostEscape.Internal57.mem_of_isRightRotEdge hedge
  have hu_gt : Sp.hi < u :=
    (Finset.mem_Icc.mp (hB_keys ▸
      (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset B u).mp hu_in_B)).1
  have hu_leX : u ≤ X.hi :=
    (Finset.mem_Icc.mp (hB_keys ▸
      (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset B u).mp hu_in_B)).2
  have hv_leX : v ≤ X.hi :=
    (Finset.mem_Icc.mp (hB_keys ▸
      (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset B v).mp hv_in_B)).2
  obtain ⟨hc1_Icc, hu_Sc1⟩ := hcov_X u (Finset.mem_Icc.mpr ⟨by omega, hu_leX⟩)
  obtain ⟨hc2_Icc, hv_Sc2⟩ := hcov_X v (Finset.mem_Icc.mpr ⟨by omega, hv_leX⟩)
  have hc1_gt_p : p < f u := by
    by_contra hle
    rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with hcp | hlt_cp
    · have := (Finset.mem_Icc.mp hu_Sc1).2; change u ≤ (subblock1 subs (f u)).hi at this
      rw [hcp] at this; dsimp only [Sp] at hu_gt; omega
    · have := hlt_idx (f u) p (Finset.mem_Icc.mp hc1_Icc).1 hlt_cp hp_len
      have := (Finset.mem_Icc.mp hu_Sc1).2; change u ≤ (subblock1 subs (f u)).hi at this
      dsimp only [Sp] at hSplo_hi hu_gt; omega
  have hfc_le : f u ≤ f v := by
    by_contra hgt
    have := hlt_idx (f v) (f u) (Finset.mem_Icc.mp hc2_Icc).1 (by omega)
      (Finset.mem_Icc.mp hc1_Icc).2
    have := (Finset.mem_Icc.mp hu_Sc1).1; have := (Finset.mem_Icc.mp hv_Sc2).2; omega
  by_cases hc_eq : f u = f v
  · exfalso
    set c₀ := f u
    have hc₀_rem : subblock1 subs c₀ ∈ remBlocks :=
      (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len _).mpr
        ⟨c₀, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hc1_Icc).2⟩, rfl⟩
    have hu_in_Sc₀ : u ∈ (subblock1 subs c₀).toSet := Finset.mem_Icc.mp hu_Sc1
    have hv_in_Sc₀ : v ∈ (subblock1 subs c₀).toSet := by
      have hv' : v ∈ (subblock1 subs (f v)).toSet := Finset.mem_Icc.mp hv_Sc2
      rwa [← hc_eq] at hv'
    have hother_not_both : ∀ C ∈ remBlocks, C ≠ subblock1 subs c₀ →
        ¬ (u ∈ C.toSet ∧ v ∈ C.toSet) := by
      intro C hC hne ⟨huC, _⟩
      obtain ⟨c', hc', rfl⟩ :=
        (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len C).mp hC
      have hidx := ((hsub_c c' (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hc').1; omega, (Finset.mem_Icc.mp hc').2⟩)).2.2.2.2.2 u
        (Finset.mem_Icc.mpr huC)).1
      exact hne (congrArg (subblock1 subs) hidx.symm)
    by_cases hfb_v :
        Solution.BucketB3PostEscape.Internal57.firstInBlock? B (subblock1 subs c₀) = some v
    · rcases hedge with ⟨L, Q, R, hv_B, hsub⟩
      have hedge' : IsRightRotEdge B u v := ⟨L, Q, R, hv_B, hsub⟩
      set S := (preorderSummarySet B remBlocks 1 : Set ℕ)
      set S' := (preorderSummarySet B' remBlocks 1 : Set ℕ)
      have hvS : v ∈ S :=
        (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB remBlocks v).mpr
          ⟨subblock1 subs c₀, hc₀_rem, hfb_v⟩
      have hfb'_u :
          Solution.BucketB3PostEscape.Internal57.firstInBlock? B' (subblock1 subs c₀) = some u := by
        rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge hB huv hedge'
          (subblock1 subs c₀)).2 ⟨hu_in_Sc₀, hv_in_Sc₀⟩]
        simp [hfb_v]
      have huS' : u ∈ S' :=
        (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB' remBlocks u).mpr
          ⟨subblock1 subs c₀, hc₀_rem, hfb'_u⟩
      have honly_B : ∀ w ∈ (subblock1 subs c₀).toSet, w ∈ S → w = v := by
        intro w hwC hwS
        obtain ⟨C, hC, hfb_w⟩ :=
          (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB remBlocks w).mp
            hwS
        obtain ⟨c', hc', rfl⟩ :=
          (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len C).mp hC
        have h1 := ((hsub_c c' (Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hc').1; omega, (Finset.mem_Icc.mp hc').2⟩)).2.2.2.2.2 w
          (Finset.mem_Icc.mpr (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb_w).2)).1
        have h2 := ((hsub_c c₀ hc1_Icc).2.2.2.2.2 w (Finset.mem_Icc.mpr hwC)).1
        have : c' = c₀ := h1.symm.trans h2
        subst this; rw [hfb_v] at hfb_w; injection hfb_w with h; exact h.symm
      have honly_B' : ∀ w ∈ (subblock1 subs c₀).toSet, w ∈ S' → w = u := by
        intro w hwC hwS'
        obtain ⟨C, hC, hfb_w⟩ :=
          (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB' remBlocks w).mp
            hwS'
        obtain ⟨c', hc', rfl⟩ :=
          (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len C).mp hC
        have h1 := ((hsub_c c' (Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hc').1; omega, (Finset.mem_Icc.mp hc').2⟩)).2.2.2.2.2 w
          (Finset.mem_Icc.mpr (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb_w).2)).1
        have h2 := ((hsub_c c₀ hc1_Icc).2.2.2.2.2 w (Finset.mem_Icc.mpr hwC)).1
        have : c' = c₀ := h1.symm.trans h2
        subst this; rw [hfb'_u] at hfb_w; injection hfb_w with h; exact h.symm
      have hiff : ∀ w, w ≠ u → w ≠ v → (w ∈ S' ↔ w ∈ S) := by
        intro w hwu hwv
        change w ∈ preorderSummarySet B' remBlocks 1 ↔ w ∈ preorderSummarySet B remBlocks 1
        rw [Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB',
            Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB]
        constructor
        · rintro ⟨C, hC, hfb'⟩
          by_cases hC_eq : C = subblock1 subs c₀
          · subst hC_eq; rw [hfb'_u] at hfb'; injection hfb' with heq; exact absurd heq.symm hwu
          · rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge hB huv hedge'
              C).1 (hother_not_both C hC hC_eq)] at hfb'
            exact ⟨C, hC, hfb'⟩
        · rintro ⟨C, hC, hfb⟩
          by_cases hC_eq : C = subblock1 subs c₀
          · subst hC_eq; rw [hfb_v] at hfb; injection hfb with heq; exact absurd heq.symm hwv
          · refine ⟨C, hC, ?_⟩
            rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge hB huv hedge'
              C).1 (hother_not_both C hC hC_eq)]
            exact hfb
      have hQ : ∀ q ∈ Q, q ∉ S := by
        intro q hq hqS
        have hsub_bst := Solution.BucketB3PostEscape.Internal57.subtreeAtKey_isBST hB v
        rw [hsub] at hsub_bst
        obtain ⟨hu_bst, _, hlt_v, _⟩ :=
          (Solution.BucketB3PostEscape.Internal57.isBST_node_iff v (.node u L Q) R).mp hsub_bst
        obtain ⟨_, _, _, hgt_u⟩ :=
          (Solution.BucketB3PostEscape.Internal57.isBST_node_iff u L Q).mp hu_bst
        have huq := hgt_u q hq
        have hqv := hlt_v q (.right hq)
        exact ne_of_lt hqv (honly_B q ⟨le_trans hu_in_Sc₀.1 (le_of_lt huq),
          le_trans (le_of_lt hqv) hv_in_Sc₀.2⟩ hqS)
      have hmap_eq := Solution.BucketB3PostEscape.Internal57.restrictTree_rotateRightEdge_swap_map
        hB huv hv_B hsub (show f u = f v from hc_eq) hvS (fun h => ne_of_lt huv (honly_B u hu_in_Sc₀ h))
        huS' (fun h => ne_of_gt huv (honly_B' v hv_in_Sc₀ h)) hiff hQ
      exact hc_out (hmap_eq.symm ▸ hc_in)
    · have hS_eq : (preorderSummarySet B' remBlocks 1 : Set ℕ) =
          (preorderSummarySet B remBlocks 1 : Set ℕ) := by
        ext w
        change w ∈ preorderSummarySet B' remBlocks 1 ↔ w ∈ preorderSummarySet B remBlocks 1
        rw [Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB',
            Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB]
        refine exists_congr fun C => and_congr_right fun hC => ?_
        by_cases hC_eq : C = subblock1 subs c₀
        · subst hC_eq
          rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge hB huv hedge
            (subblock1 subs c₀)).2 ⟨hu_in_Sc₀, hv_in_Sc₀⟩]
          simp [hfb_v]
        · rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge hB huv hedge
            C).1 (hother_not_both C hC hC_eq)]
      have hv_not_S : v ∉ (preorderSummarySet B remBlocks 1 : Set ℕ) := by
        intro hvS
        obtain ⟨C, hC, hfb⟩ :=
          (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB remBlocks v).mp
            hvS
        obtain ⟨c', hc', rfl⟩ :=
          (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len C).mp hC
        have h1 := ((hsub_c c' (Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hc').1; omega, (Finset.mem_Icc.mp hc').2⟩)).2.2.2.2.2 v
          (Finset.mem_Icc.mpr (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb).2)).1
        have : c' = c₀ := h1.symm.trans hc_eq.symm
        subst this; exact hfb_v hfb
      rw [hS_eq] at hLCA_B'
      have htree_eq : preorderSummaryBST B' remBlocks 1 = preorderSummaryBST B remBlocks 1 := by
        unfold preorderSummaryBST; rw [hS_eq]
        exact (Solution.BucketB3PostEscape.Internal57.h_3_1_rightRot (@w_fact_3_3) hB hLCA_B huv
          hedge hLCA_B').2 (fun h => hv_not_S h.2)
      exact hc_out (by change c ∉ leftSpine ((preorderSummaryBST B' remBlocks 1).map f) at *; rw [htree_eq]; exact hc_in)
  · have hlt_f : f u < f v := lt_of_le_of_ne hfc_le hc_eq
    have hnot_same : ∀ C ∈ remBlocks, ¬ (u ∈ C.toSet ∧ v ∈ C.toSet) := by
      rintro C hC ⟨huC, hvC⟩
      obtain ⟨c', hc', rfl⟩ :=
        (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len C).mp hC
      have hc'_full : c' ∈ Finset.Icc 1 subs.length :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hc').1; omega, (Finset.mem_Icc.mp hc').2⟩
      have h1 := ((hsub_c c' hc'_full).2.2.2.2.2 u (Finset.mem_Icc.mpr huC)).1
      have h2 := ((hsub_c c' hc'_full).2.2.2.2.2 v (Finset.mem_Icc.mpr hvC)).1
      exact hc_eq (h1.trans h2.symm)
    have hS_eq : (preorderSummarySet B' remBlocks 1 : Set ℕ) =
        (preorderSummarySet B remBlocks 1 : Set ℕ) := by
      ext w
      change w ∈ preorderSummarySet B' remBlocks 1 ↔ w ∈ preorderSummarySet B remBlocks 1
      rw [Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB',
          Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB]
      refine exists_congr fun C => and_congr_right fun hC => ?_
      rw [(Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge hB huv hedge C).1
        (hnot_same C hC)]
    by_cases h_in_S : u ∈ preorderSummarySet B remBlocks 1 ∧ v ∈ preorderSummarySet B remBlocks 1
    · have hG_rot := ((Solution.BucketB3PostEscape.Internal57.summary_singleRot_proj
        (@w_fact_3_3) hValid ℓ X hX hp1 hp2 hB hB_keys huv hedge).2 hlt_f h_in_S.1 h_in_S.2).2
      have hfv_eq : f v = c := by
        by_contra hne
        exact hc_out (hG_rot.symm ▸ mem_leftSpine_rotateRightEdge_ne _ (f u) (f v) c hc_in
          (Ne.symm hne))
      obtain ⟨C, hC, hfb_v⟩ :=
        (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hB remBlocks v).mp
          h_in_S.2
      obtain ⟨c', hc', rfl⟩ :=
        (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len C).mp hC
      have hc'_eq : c' = c := by
        have h1 := ((hsub_c c' (Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hc').1; omega, (Finset.mem_Icc.mp hc').2⟩)).2.2.2.2.2 v
          (Finset.mem_Icc.mpr (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb_v).2)).1
        exact h1.symm.trans hfv_eq
      subst hc'_eq
      refine ⟨by omega, by omega, hu_Sc1, ?_, hfb_v⟩
      simpa only [hfv_eq] using hv_Sc2
    · exfalso
      rw [hS_eq] at hLCA_B'
      have htree_eq : preorderSummaryBST B' remBlocks 1 = preorderSummaryBST B remBlocks 1 := by
        unfold preorderSummaryBST; rw [hS_eq]
        exact (Solution.BucketB3PostEscape.Internal57.h_3_1_rightRot (@w_fact_3_3) hB hLCA_B huv
          hedge hLCA_B').2 h_in_S
      exact hc_out (by change c ∉ leftSpine ((preorderSummaryBST B' remBlocks 1).map f) at *; rw [htree_eq]; exact hc_in)

private theorem active_window_basic {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P)
    (ℓ : Fin M) (X : IntervalBlock) (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc)
    {p : ℕ} (hp : p ∈ Finset.Icc 1
      ((childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1)) :
    let subs := childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X
    let Sp := subblock1 subs p
    let tStart := proc.popStepIdx Sp.lo
    let tEmpty := tauEmpty proc Sp
    Sp.lo ≤ sMax proc Sp ∧ sMax proc Sp ≤ Sp.hi ∧
    tStart < tEmpty ∧ tEmpty ≤ proc.steps.length ∧
    ∀ τ, tStart ≤ τ → τ < tEmpty →
      sMax proc Sp ∈ keyFinset (proc.treeAt τ) ∧
      proc.treeAt τ ≠ .nil ∧
      (∃ m₀ ∈ Sp.toFinset, (proc.treeAt τ).minKey? = some m₀) ∧
      (∀ w, proc.steps[τ]? = some (.push w) → w < sMax proc Sp) ∧
      (∀ s', proc.steps[τ]? = some (.pop s') → s' ∈ Sp.toFinset) := by
  dsimp only
  have hK2 := Solution.BucketB3PostEscape.Internal57.validScaleTree_K_X_ge_two hValid ℓ X hX
  obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
  obtain ⟨hX1, _, hXP, _, hsub_c, _, _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
  obtain ⟨htStart_lt, htau_le_tEnd, htEnd_lt, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.tauEmpty_window_bounds hValid proc ℓ X hX hp1 hp2
  obtain ⟨_, hpop, hpop_mono, _, hins⟩ :=
    Solution.BucketB3PostEscape.Internal57.popStepIdx_and_insStep_props proc
  obtain ⟨hproc_inv, hproc_step⟩ :=
    Solution.BucketB3PostEscape.Internal57.proc_tree_bst_and_step_keys proc
  set subs := childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X
  set Sp := subblock1 subs p
  obtain ⟨_, _, hX_Splo, hSplo_hi, hSphi_X, _⟩ :=
    hsub_c p (Finset.mem_Icc.mpr ⟨hp1, by omega⟩)
  have hSplo_Icc : Sp.lo ∈ Finset.Icc 1 P :=
    Finset.mem_Icc.mpr ⟨le_trans hX1 hX_Splo, le_trans hSplo_hi (le_trans hSphi_X hXP)⟩
  obtain ⟨htStart_len, htStart_some, _⟩ := hpop Sp.lo hSplo_Icc
  have hSplo_in : Sp.lo ∈ keyFinset (proc.treeAt (proc.popStepIdx Sp.lo)) ∩ Sp.toFinset := by
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_Icc.mpr ⟨le_rfl, hSplo_hi⟩⟩
    have hst := hproc_step (proc.popStepIdx Sp.lo) htStart_len
    have hop : proc.steps[proc.popStepIdx Sp.lo]'htStart_len = .pop Sp.lo := by
      rw [List.getElem?_eq_getElem htStart_len] at htStart_some; injection htStart_some
    rw [hop] at hst; exact hst.1
  have hsmax_ge : Sp.lo ≤ sMax proc Sp := Finset.le_sup (f := id) hSplo_in
  have hsmax_le : sMax proc Sp ≤ Sp.hi :=
    Finset.sup_le fun v hv => (Finset.mem_Icc.mp (Finset.mem_inter.mp hv).2).2
  have hsmax_in_start : sMax proc Sp ∈ keyFinset (proc.treeAt (proc.popStepIdx Sp.lo)) := by
    obtain ⟨v, hv_in, hv_eq⟩ :=
      Finset.exists_mem_eq_sup _ ⟨Sp.lo, hSplo_in⟩ id
    rw [show sMax proc Sp = v from hv_eq]
    exact (Finset.mem_inter.mp hv_in).1
  have hsmax_Icc : sMax proc Sp ∈ Finset.Icc 1 P :=
    Finset.mem_Icc.mpr ⟨le_trans hX1 (le_trans hX_Splo hsmax_ge),
      le_trans hsmax_le (le_trans hSphi_X hXP)⟩
  have hins_lt : proc.insStep (sMax proc Sp) < proc.popStepIdx Sp.lo :=
    ((hins (sMax proc Sp) hsmax_Icc).2.2.2 (proc.popStepIdx Sp.lo) (le_of_lt htStart_len)).mp
      hsmax_in_start |>.1
  have htEmpty_len : tauEmpty proc Sp ≤ proc.steps.length := le_trans htau_le_tEnd (le_of_lt htEnd_lt)
  refine ⟨hsmax_ge, hsmax_le, htStart_lt, htEmpty_len, fun τ hτ_s hτ_e => ?_⟩
  have hτ_len : τ < proc.steps.length := lt_of_lt_of_le hτ_e htEmpty_len
  have hτ_le_pop_smax : τ ≤ proc.popStepIdx (sMax proc Sp) := by
    unfold tauEmpty at hτ_e; omega
  have hsmax_in_τ : sMax proc Sp ∈ keyFinset (proc.treeAt τ) :=
    ((hins (sMax proc Sp) hsmax_Icc).2.2.2 τ (le_of_lt hτ_len)).mpr
      ⟨lt_of_lt_of_le hins_lt hτ_s, hτ_le_pop_smax⟩
  have hne : proc.treeAt τ ≠ .nil := by
    intro hnil; rw [hnil] at hsmax_in_τ; simp [keyFinset] at hsmax_in_τ
  obtain ⟨ht_bst, ht_sub⟩ := hproc_inv τ (le_of_lt hτ_len)
  have hmin_exists : ∃ m₀, (proc.treeAt τ).minKey? = some m₀ := by
    have : (proc.treeAt τ).minKey? ≠ none := by
      cases htr : proc.treeAt τ with
      | nil => exact absurd htr hne
      | node k l r =>
        intro hn
        clear ht_bst ht_sub hsmax_in_τ hne htr
        have aux : ∀ (t : BinaryTree ℕ), t ≠ .nil → t.minKey? ≠ none := by
          intro t; induction t with
          | nil => intro h; exact absurd rfl h
          | node x lx _ ihl _ =>
            intro _
            cases lx with
            | nil => simp [BinaryTree.minKey?]
            | node y ly ry =>
              rw [BinaryTree.minKey?]
              cases (BinaryTree.node y ly ry).minKey? <;> simp
        exact aux (.node k l r) (by simp) hn
    exact Option.ne_none_iff_exists'.mp this
  obtain ⟨m₀, hm₀⟩ := hmin_exists
  obtain ⟨hm₀_mem, hm₀_le⟩ :=
    (Solution.BucketB3PostEscape.Internal57.minKey?_mem_and_le ht_bst).mp hm₀
  have hm₀_kf : m₀ ∈ keyFinset (proc.treeAt τ) :=
    (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _ m₀).mp hm₀_mem
  have hm₀_Icc : m₀ ∈ Finset.Icc 1 P := ht_sub hm₀_kf
  have hm₀_le_smax : m₀ ≤ sMax proc Sp :=
    hm₀_le _ ((Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _ _).mpr hsmax_in_τ)
  have hSplo_le_m₀ : Sp.lo ≤ m₀ := by
    have hτ_le_pop_m₀ := ((hins m₀ hm₀_Icc).2.2.2 τ (le_of_lt hτ_len)).mp hm₀_kf |>.2
    exact (hpop_mono Sp.lo hSplo_Icc m₀ hm₀_Icc).2.mpr (le_trans hτ_s hτ_le_pop_m₀)
  refine ⟨hsmax_in_τ, hne, ⟨m₀, Finset.mem_Icc.mpr ⟨hSplo_le_m₀, le_trans hm₀_le_smax hsmax_le⟩,
    hm₀⟩, ?_, ?_⟩
  · intro w hw
    have hval := (Solution.BucketB3PostEscape.Internal57.proc_step_at proc hτ_len).1
    have hop : proc.steps[τ]'hτ_len = .push w := by
      rw [List.getElem?_eq_getElem hτ_len] at hw; injection hw
    rw [hop] at hval
    exact hval.2.2.1 (sMax proc Sp)
      ((Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _ _).mpr hsmax_in_τ)
  · intro s' hs'
    have hst := hproc_step τ hτ_len
    have hop : proc.steps[τ]'hτ_len = .pop s' := by
      rw [List.getElem?_eq_getElem hτ_len] at hs'; injection hs'
    rw [hop] at hst
    rw [hm₀] at hst
    injection hst.2.1 with heq; subst heq
    exact Finset.mem_Icc.mpr ⟨hSplo_le_m₀, le_trans hm₀_le_smax hsmax_le⟩

private theorem foldl_adjacentPairs_evict
    {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) (ℓ : Fin M) (X : IntervalBlock)
    (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc)
    {p c : ℕ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1) :
    let subs := childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X
    let Sp := subblock1 subs p
    let I_Xp : Set ℕ := {u : ℕ | Sp.hi < u ∧ u ≤ X.hi}
    let G_of : BinaryTree ℕ → BinaryTree ℕ :=
      fun B => (preorderSummaryBST B (subs.drop p) 1).map (subblockIndex1 subs)
    ∀ (n : ℕ) (ys : List ℕ) (t : BinaryTree ℕ) (pref suff : List ℕ),
      t.IsBST →
      keyFinset (restrictTree t I_Xp) = Finset.Icc (Sp.hi + 1) X.hi →
      leftSpine t = pref ++ ys ++ suff →
      c ∈ leftSpine (G_of (restrictTree t I_Xp)) →
      c ∉ leftSpine (G_of (restrictTree
        (((adjacentPairs ys).take n).foldl (fun acc pr => rotateRightEdge acc pr.1 pr.2) t)
        I_Xp)) →
      ∃ idx < n, ∃ u v : ℕ,
        ys[2 * idx]? = some u ∧ ys[2 * idx + 1]? = some v ∧
        let c' := subblockIndex1 subs u
        p + 1 ≤ c' ∧ c' < c ∧
        u ∈ (subblock1 subs c').toFinset ∧
        v ∈ (subblock1 subs c).toFinset ∧
        Solution.BucketB3PostEscape.Internal57.firstInBlock? (restrictTree t I_Xp)
          (subblock1 subs c) = some v := by
  dsimp only
  set subs := childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X
  set Sp := subblock1 subs p
  set I_Xp : Set ℕ := {u : ℕ | Sp.hi < u ∧ u ≤ X.hi}
  set G_of : BinaryTree ℕ → BinaryTree ℕ :=
    fun B => (preorderSummaryBST B (subs.drop p) 1).map (subblockIndex1 subs)
  obtain ⟨_, _, _, _, _, hlt_idx, _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
  intro n
  induction n with
  | zero => intro ys t _ _ _ _ _ hin hout; simp at hout; exact absurd hin hout
  | succ n ih =>
    intro ys t pref suff ht hkeys hls hin hout
    cases ys with
    | nil => simp [adjacentPairs] at hout; exact absurd hin hout
    | cons a ys' =>
      cases ys' with
      | nil => simp [adjacentPairs] at hout; exact absurd hin hout
      | cons b rest =>
        simp only [adjacentPairs, List.take_succ_cons, List.foldl_cons] at hout
        have ha_ls : (leftSpine t)[pref.length]? = some a := by
          rw [hls, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hb_ls : (leftSpine t)[pref.length + 1]? = some b := by
          rw [hls, List.append_assoc, List.getElem?_append_right (by omega),
              show pref.length + 1 - pref.length = 1 by omega]; rfl
        obtain ⟨hab, hedge_t, hls_rot⟩ :=
          Solution.BucketB3PostEscape.Internal57.leftSpine_adj_of_getElem? ht ha_ls hb_ls
        set t' := rotateRightEdge t a b
        have ht'_bst : t'.IsBST :=
          Solution.BucketB3PostEscape.Internal57.rotateRightEdge_isBST ht a b
        have hls_t' : leftSpine t' = (pref ++ [a]) ++ rest ++ suff := by
          rw [hls_rot, hls, List.append_assoc]
          simp only [List.cons_append]
          rw [Solution.BucketB3PostEscape.Internal57.removeAt_append_two]
          simp [List.append_assoc]
        have hB_bst : (restrictTree t I_Xp).IsBST :=
          (w_fact_3_3 t I_Xp ht
            (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)).1.1
        by_cases hab_I : a ∈ I_Xp ∧ b ∈ I_Xp
        · obtain ⟨hedge_B, hrot_B⟩ :=
            (Solution.BucketB3PostEscape.Internal57.h_3_1_rightRot (@w_fact_3_3) ht
              (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _) hab hedge_t
              (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)).1 hab_I
          have hkeys' : keyFinset (restrictTree t' I_Xp) = Finset.Icc (Sp.hi + 1) X.hi := by
            rw [hrot_B, Solution.BucketB3PostEscape.Internal57.keyFinset_rotateRightEdge, hkeys]
          by_cases hc_t' : c ∈ leftSpine (G_of (restrictTree t' I_Xp))
          · obtain ⟨idx, hidx_lt, u, v, hu, hv, hc'1, hc'c, hu_S, hv_S, hfb'⟩ :=
              ih rest t' (pref ++ [a]) suff ht'_bst hkeys' hls_t' hc_t' hout
            refine ⟨idx + 1, by omega, u, v, ?_, ?_, hc'1, hc'c, hu_S, hv_S, ?_⟩
            · simpa [show 2 * (idx + 1) = (2 * idx) + 2 by omega] using hu
            · simpa [show 2 * (idx + 1) + 1 = (2 * idx + 1) + 2 by omega] using hv
            · have hpw_t := Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt ht
              have hbu : b < u := by
                have hu_ls : (leftSpine t)[pref.length + 2 + 2 * idx]? = some u := by
                  rw [hls, List.append_assoc, List.getElem?_append_right (by omega),
                      show pref.length + 2 + 2 * idx - pref.length = 2 * idx + 2 by omega]
                  simp only [List.cons_append, List.getElem?_cons_succ]
                  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hu).1]
                  exact hu
                obtain ⟨hb_lt, hb_eq⟩ := List.getElem?_eq_some_iff.mp hb_ls
                obtain ⟨hu_lt, hu_eq⟩ := List.getElem?_eq_some_iff.mp hu_ls
                have := List.pairwise_iff_getElem.mp hpw_t _ _ hb_lt hu_lt (by omega)
                rwa [hb_eq, hu_eq] at this
              have hc_le_K : c ≤ subs.length := by
                obtain ⟨_, _, _, _, hG_keys⟩ :=
                  Solution.BucketB3PostEscape.Internal57.summary_bst_and_keys_of_blockBST
                    (@w_fact_3_3) hValid ℓ X hX hp1 hp2 hB_bst hkeys
                have := hG_keys ▸ (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _
                  c).mp (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hin)
                exact (Finset.mem_Icc.mp this).2
              have hnot_both : ¬ (a ∈ (subblock1 subs c).toSet ∧ b ∈ (subblock1 subs c).toSet) := by
                rintro ⟨_, hbC⟩
                have hlt := hlt_idx (subblockIndex1 subs u) c (by omega) hc'c hc_le_K
                have hu_hi := (Finset.mem_Icc.mp hu_S).2
                change u ≤ (subblock1 subs (subblockIndex1 subs u)).hi at hu_hi
                change (subblock1 subs c).lo ≤ b ∧ b ≤ (subblock1 subs c).hi at hbC
                dsimp only [subs] at *
                omega
              rw [hrot_B, (Solution.BucketB3PostEscape.Internal57.firstInBlock?_rotateRightEdge
                hB_bst hab hedge_B (subblock1 subs c)).1 hnot_both] at hfb'
              exact hfb'
          · rw [hrot_B] at hc_t'
            obtain ⟨hc'1, hc'c, ha_S, hb_S, hfb⟩ :=
              summary_singleRot_evict hValid ℓ X hX hp1 hp2 hB_bst hkeys hab hedge_B hin hc_t'
            exact ⟨0, by omega, a, b, rfl, rfl, hc'1, hc'c, ha_S, hb_S, hfb⟩
        · have heq_B : restrictTree t' I_Xp = restrictTree t I_Xp :=
            (Solution.BucketB3PostEscape.Internal57.h_3_1_rightRot (@w_fact_3_3) ht
              (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _) hab hedge_t
              (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)).2 hab_I
          obtain ⟨idx, hidx_lt, u, v, hu, hv, hc'1, hc'c, hu_S, hv_S, hfb'⟩ :=
            ih rest t' (pref ++ [a]) suff ht'_bst (heq_B ▸ hkeys) hls_t' (heq_B ▸ hin) hout
          refine ⟨idx + 1, by omega, u, v, ?_, ?_, hc'1, hc'c, hu_S, hv_S, heq_B ▸ hfb'⟩
          · simpa [show 2 * (idx + 1) = (2 * idx) + 2 by omega] using hu
          · simpa [show 2 * (idx + 1) + 1 = (2 * idx + 1) + 2 by omega] using hv

private theorem phaseSummaryBST_eviction_v4
    {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P)
    (ℓ : Fin M) (X : IntervalBlock) (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc)
    {p : ℕ} (hp : p ∈ Finset.Icc 1
      ((childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1))
    {idag c : ℕ}
    (hidag_start : proc.popStepIdx
      (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p).lo ≤ idag)
    (hidag_empty : idag < tauEmpty proc
      (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p))
    (hc_start : c ∈ leftSpine (phaseSummaryBST P proc (scaleTreePartitionChain T P M)
      (ℓ.val + 1) X p
      (proc.popStepIdx (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p).lo)))
    (hc_not : c ∉ leftSpine (phaseSummaryBST P proc (scaleTreePartitionChain T P M)
      (ℓ.val + 1) X p idag)) :
    let chain := scaleTreePartitionChain T P M
    let subs := childSubblocks (chain ℓ.succ) X
    let Sp := subblock1 subs p
    ∃ τ ∈ Finset.Ico (proc.popStepIdx Sp.lo) idag,
      ∃ c' ∈ Finset.Icc (p + 1) (c - 1),
        (∃ u v, proc.steps[τ]? = some (.upperRot u v) ∧
          u ∈ (subblock1 subs c').toFinset ∧ v ∈ (subblock1 subs c).toFinset) ∨
        (∃ e ∈ proc.rInt, e.stepIdx = τ ∧
          e.x ∈ (subblock1 subs c').toFinset ∧ e.y ∈ (subblock1 subs c).toFinset ∧
          (subblock1 subs c).hi < e.z) := by
  dsimp only
  set chain := scaleTreePartitionChain T P M
  set subs := childSubblocks (chain ℓ.succ) X
  set Sp := subblock1 subs p
  set tStart := proc.popStepIdx Sp.lo
  set I_Xp : Set ℕ := {u : ℕ | Sp.hi < u ∧ u ≤ X.hi}
  obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
  obtain ⟨_, hsmax_le, _, htEmpty_len, haw⟩ := active_window_basic hValid proc ℓ X hX hp
  obtain ⟨_, htau_le_tEnd, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.tauEmpty_window_bounds hValid proc ℓ X hX hp1 hp2
  obtain ⟨hBp_all, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.phaseBlockBST_props (@w_fact_3_3) hValid proc ℓ X hX
      hp1 hp2
  obtain ⟨hproc_inv, _⟩ := Solution.BucketB3PostEscape.Internal57.proc_tree_bst_and_step_keys proc
  -- Find a single transition step `τ ∈ [tStart, idag)` where `c` exits `leftSpine G_p`
  have hex_step : ∀ k : ℕ, tStart ≤ k →
      c ∉ leftSpine (phaseSummaryBST P proc chain (ℓ.val + 1) X p k) →
      ∃ τ ∈ Finset.Ico tStart k,
        c ∈ leftSpine (phaseSummaryBST P proc chain (ℓ.val + 1) X p τ) ∧
        c ∉ leftSpine (phaseSummaryBST P proc chain (ℓ.val + 1) X p (τ + 1)) := by
    intro k
    induction k with
    | zero =>
      intro h0 hnot
      have : tStart = 0 := by omega
      rw [this] at hc_start; exact absurd hc_start hnot
    | succ k ih =>
      intro hle hnot
      by_cases hck : c ∈ leftSpine (phaseSummaryBST P proc chain (ℓ.val + 1) X p k)
      · exact ⟨k, Finset.mem_Ico.mpr ⟨by
          by_contra hgt
          have : tStart = k + 1 := by omega
          rw [this] at hc_start; exact absurd hc_start hnot, Nat.lt_succ_self k⟩, hck, hnot⟩
      · have htk : tStart ≤ k := by
          by_contra hgt
          have : tStart = k + 1 := by omega
          rw [this] at hc_start; exact absurd hc_start hnot
        obtain ⟨τ, hτ, h1, h2⟩ := ih htk hck
        exact ⟨τ, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hτ).1,
          lt_trans (Finset.mem_Ico.mp hτ).2 (Nat.lt_succ_self k)⟩, h1, h2⟩
  obtain ⟨τ, hτ_Ico, hc_τ, hc_τ1⟩ := hex_step idag hidag_start hc_not
  obtain ⟨hτ_s, hτ_idag⟩ := Finset.mem_Ico.mp hτ_Ico
  have hτ_e : τ < tauEmpty proc Sp := lt_trans hτ_idag hidag_empty
  have hτ_len : τ < proc.steps.length := lt_of_lt_of_le hτ_e htEmpty_len
  have hτ_le_tEnd : τ ≤ proc.popStepIdx (subblock1 subs (p + 1)).lo :=
    le_of_lt (lt_of_lt_of_le hτ_e htau_le_tEnd)
  obtain ⟨_, ht_ne, _, hpush_lt, hpop_Sp⟩ := haw τ hτ_s hτ_e
  obtain ⟨hBp_bst, hBp_keys⟩ := hBp_all τ hτ_le_tEnd
  obtain ⟨hext_bst, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.cartesianExt_isBST_and_keys proc (le_of_lt hτ_len)
  obtain ⟨ht_bst, _⟩ := hproc_inv τ (le_of_lt hτ_len)
  have hG_τ := Solution.BucketB3PostEscape.Internal57.phaseSummaryBST_eq proc chain ℓ X p τ
  have hG_τ1 := Solution.BucketB3PostEscape.Internal57.phaseSummaryBST_eq proc chain ℓ X p (τ + 1)
  have hB_τ := Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X p τ
  have hB_τ1 := Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X p (τ + 1)
  have hlaws := Solution.BucketB3PostEscape.Internal57.cartesianExt_step_laws proc hτ_len
  cases hop : proc.steps[τ]'hτ_len with
  | shift =>
    exfalso
    rw [hop] at hlaws
    rw [hG_τ1, hB_τ1, hlaws, ← hB_τ, ← hG_τ] at hc_τ1
    exact hc_τ1 hc_τ
  | push w =>
    exfalso
    have hop_some : proc.steps[τ]? = some (.push w) := by
      rw [List.getElem?_eq_getElem hτ_len, hop]
    have hw_lt : w < sMax proc Sp := hpush_lt w hop_some
    have hw_lt_I : ∀ u ∈ I_Xp, w < u := fun u hu => lt_of_lt_of_le hw_lt (le_trans hsmax_le (le_of_lt hu.1))
    obtain ⟨hval, hst⟩ := Solution.BucketB3PostEscape.Internal57.proc_step_at proc hτ_len
    have hu_step := (Solution.BucketB3PostEscape.Internal57.uSetAt_props proc).2 τ hτ_len
    rw [hop] at hval hst hu_step
    rcases hval with ⟨_, _, hlt_all, hnil_iff, hb_ls⟩
    rcases hu_step with ⟨hw_U, hU_next, hmin_ins⟩
    have hmin_cart : ∀ y ∈ Solution.BucketB3PostEscape.Internal57.uSetAt proc τ, y ≠ w →
        Solution.BucketB3PostEscape.Internal57.cartLt proc.insStep w y := fun y hy hne =>
      Or.inl (hmin_ins y (Finset.mem_erase.mpr ⟨hne, hy⟩))
    cases hb : (proc.stateAt τ).2 with
    | none => exact absurd (hnil_iff.mpr hb) ht_ne
    | some b =>
      have ht_next : proc.treeAt (τ + 1) =
          modifyLeftAt (proc.treeAt τ) b (fun L1 => .node w .nil L1) := by
        have := congrArg Prod.fst hst; simp only [FoldedOp.step, hb] at this; exact this
      have hB_eq : phaseBlockBST P proc chain (ℓ.val + 1) X p τ =
          phaseBlockBST P proc chain (ℓ.val + 1) X p (τ + 1) := by
        rw [hB_τ, hB_τ1, Solution.BucketB3PostEscape.Internal57.cartesianExt_def,
            Solution.BucketB3PostEscape.Internal57.cartesianExt_def, hU_next, ht_next]
        exact restrictTree_push_modifyLeftAt proc.insStep _ I_Xp hw_U hmin_cart hw_lt_I none
          ht_bst Finset.disjoint_sdiff (hb_ls b hb) (fun z hz => ⟨hlt_all z hz, trivial⟩)
      rw [hG_τ1, ← hB_eq, ← hG_τ] at hc_τ1
      exact hc_τ1 hc_τ
  | upperRot u v =>
    rw [hop] at hlaws
    rcases hlaws with ⟨huv, hedge_ext, hext_next⟩
    by_cases huv_I : u ∈ I_Xp ∧ v ∈ I_Xp
    · obtain ⟨hedge_B, hrot_B⟩ :=
        (Solution.BucketB3PostEscape.Internal57.h_3_1_rightRot (@w_fact_3_3) hext_bst
          (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _) huv hedge_ext
          (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)).1 huv_I
      rw [← hB_τ] at hedge_B hrot_B
      rw [hG_τ] at hc_τ
      rw [hG_τ1, hB_τ1, hext_next, hrot_B] at hc_τ1
      obtain ⟨hc'1, hc'c, hu_S, hv_S, _⟩ :=
        summary_singleRot_evict hValid ℓ X hX hp1 hp2 hBp_bst hBp_keys huv hedge_B hc_τ hc_τ1
      refine ⟨τ, hτ_Ico, subblockIndex1 subs u,
        Finset.mem_Icc.mpr ⟨hc'1, Nat.le_sub_one_of_lt hc'c⟩,
        Or.inl ⟨u, v, by rw [List.getElem?_eq_getElem hτ_len, hop], hu_S, hv_S⟩⟩
    · exfalso
      have heq_B :=
        (Solution.BucketB3PostEscape.Internal57.h_3_1_rightRot (@w_fact_3_3) hext_bst
          (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _) huv hedge_ext
          (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)).2 huv_I
      rw [hG_τ1, hB_τ1, hext_next, heq_B, ← hB_τ, ← hG_τ] at hc_τ1
      exact hc_τ1 hc_τ
  | pop s' =>
    rw [hop] at hlaws
    rcases hlaws with ⟨b, hb1_eq, hb_ls, hls_ext, hmin_ext, hext_next, _⟩
    have hop_some : proc.steps[τ]? = some (.pop s') := by
      rw [List.getElem?_eq_getElem hτ_len, hop]
    have hs'_Sp : s' ∈ Sp.toFinset := hpop_Sp s' hop_some
    have hs'_not_I : s' ∉ I_Xp := fun h => by
      have := (Finset.mem_Icc.mp hs'_Sp).2; have := h.1; omega
    have hext_ne : cartesianExt proc τ ≠ .nil := by
      intro hn; rw [hn] at hmin_ext; simp [BinaryTree.minKey?] at hmin_ext
    set t₀ := spliceMin (cartesianExt proc τ)
    obtain ⟨ht₀_bst, _⟩ :=
      Solution.BucketB3PostEscape.Internal57.spliceMin_spec hext_bst hmin_ext
    have ht₀_proj : restrictTree t₀ I_Xp = phaseBlockBST P proc chain (ℓ.val + 1) X p τ := by
      rw [hB_τ]
      exact ((w_fact_3_3 (cartesianExt proc τ) I_Xp hext_bst
        (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)).2.2
        hext_ne).1.2 s' hmin_ext |>.2 hs'_not_I
    set sub := takeThrough (leftSpine (proc.treeAt τ)) b
    set h := (sub.length - 1 - 1) / 2
    obtain ⟨⟨suff_ls, hsuff_eq⟩, hne_sub, hpw_sub, _, _, _⟩ :=
      Solution.BucketB3PostEscape.Internal57.takeThrough_props
        (Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt ht_bst) hb_ls
    have htail_eq : (leftSpine (proc.treeAt τ)).tail = sub.tail ++ suff_ls := by
      rw [← hsuff_eq]; dsimp only [sub]
      cases hsub : takeThrough (leftSpine (proc.treeAt τ)) b with
      | nil => exact absurd hsub hne_sub
      | cons _ _ => rfl
    obtain ⟨pref_ext, hls_sp_ext⟩ :=
      Solution.BucketB3PostEscape.Internal57.leftSpine_spliceMin_suffix (cartesianExt proc τ)
        hext_ne
    have hls_t₀ : leftSpine t₀ = pref_ext ++ sub.tail ++ suff_ls := by
      rw [hls_sp_ext, hls_ext, htail_eq, List.append_assoc]
    rw [hG_τ, ← ht₀_proj] at hc_τ
    rw [hG_τ1, hB_τ1, hext_next] at hc_τ1
    obtain ⟨idx, hidx_lt, w, v, hw_tl, hv_tl, hc'1, hc'c, hw_S, hv_S, hfb_t₀⟩ :=
      foldl_adjacentPairs_evict hValid ℓ X hX hp1 hp2 h sub.tail t₀ pref_ext suff_ls
        ht₀_bst (ht₀_proj ▸ hBp_keys) hls_t₀ hc_τ hc_τ1
    rw [ht₀_proj] at hfb_t₀
    have sub_of_tail : ∀ k x, sub.tail[k]? = some x → sub[k + 1]? = some x := by
      intro k x hk
      cases hsub : sub with
      | nil => rw [hsub] at hk; simp at hk
      | cons hd tl => rw [hsub] at hk; simpa using hk
    set j := idx + 1
    have hw_sub : sub[2 * j - 1]? = some w := by
      simpa [show 2 * j - 1 = 2 * idx + 1 by omega] using sub_of_tail (2 * idx) w hw_tl
    have hv_sub : sub[2 * j]? = some v := by
      simpa [show 2 * j = (2 * idx + 1) + 1 by omega] using sub_of_tail (2 * idx + 1) v hv_tl
    have hz_lt : 2 * j + 1 < sub.length := by dsimp [h, j] at *; omega
    set z'' := sub[2 * j + 1]'hz_lt
    have hv_lt_z : v < z'' := by
      obtain ⟨hv_lt, hv_eq⟩ := List.getElem?_eq_some_iff.mp hv_sub
      have := List.pairwise_iff_getElem.mp hpw_sub _ _ hv_lt hz_lt (by omega)
      rwa [hv_eq] at this
    have hz_gt_hi : (subblock1 subs c).hi < z'' := by
      by_cases hz_X : z'' ≤ X.hi
      · have hz_in_ls_ext : z'' ∈ leftSpine (cartesianExt proc τ) := by
          rw [hls_ext, ← hsuff_eq]
          exact List.mem_append_left _ (List.getElem_mem hz_lt)
        have hv_gt_Sp : Sp.hi < v := by
          have hv_mem_B := (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb_t₀).1
          exact (Finset.mem_Icc.mp (hBp_keys ▸
            (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _ v).mp hv_mem_B)).1
        have hz_in_ls_B : z'' ∈ leftSpine (phaseBlockBST P proc chain (ℓ.val + 1) X p τ) := by
          rw [hB_τ]
          exact Solution.BucketB3PostEscape.Internal57.mem_leftSpine_restrictTree hext_bst
            (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)
            hz_in_ls_ext ⟨lt_trans hv_gt_Sp hv_lt_z, hz_X⟩
        exact firstInBlock?_leftSpine_lt_hi hBp_bst hfb_t₀ hz_in_ls_B hv_lt_z
      · have hc_le_K : c ≤ subs.length := by
          obtain ⟨_, _, _, _, hG_keys⟩ :=
            Solution.BucketB3PostEscape.Internal57.summary_bst_and_keys_of_blockBST
              (@w_fact_3_3) hValid ℓ X hX hp1 hp2 hBp_bst hBp_keys
          rw [ht₀_proj] at hc_τ
          have := hG_keys ▸ (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _
            c).mp (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hc_τ)
          exact (Finset.mem_Icc.mp this).2
        obtain ⟨_, _, _, _, hsub_c, _, _, _, _, _⟩ :=
          Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
        have hSc_X := (hsub_c c (Finset.mem_Icc.mpr ⟨by omega, hc_le_K⟩)).2.2.2.2.1
        change (subblock1 subs c).hi ≤ X.hi at hSc_X
        omega
    let e : InternalPopRot := ⟨τ, s', j, h, w, v, z''⟩
    have he_rInt : e ∈ proc.rInt := by
      rw [Solution.BucketB3PostEscape.Internal57.mem_rInt_iff]
      refine ⟨hτ_len, b, hop, hb1_eq, rfl, Nat.succ_le_succ (Nat.zero_le idx),
        Nat.succ_le_of_lt hidx_lt, hw_sub, hv_sub, List.getElem?_eq_getElem hz_lt⟩
    exact ⟨τ, hτ_Ico, subblockIndex1 subs w,
      Finset.mem_Icc.mpr ⟨hc'1, Nat.le_sub_one_of_lt hc'c⟩,
      Or.inr ⟨e, he_rInt, rfl, hw_S, hv_S, hz_gt_hi⟩⟩

private theorem leadExit_unique_v4 {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P)
    (ℓ : Fin M) (X : IntervalBlock) (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc)
    {p c : ℕ} (hp : p ∈ Finset.Icc 1
      ((childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1))
    (hc_Fp : c ∈ promotedSubblockIndices P proc (scaleTreePartitionChain T P M) (ℓ.val + 1) X p) :
    let chain := scaleTreePartitionChain T P M
    let subs := childSubblocks (chain ℓ.succ) X
    let ℓ_val := ℓ.val + 1
    ∃ e₀ ∈ leadExitSet P proc chain ℓ_val X p,
      e₀ ∈ vXp P proc chain ℓ_val X p ∧
      e₀.x ∈ (subblock1 subs c).toFinset ∧
      leadPopKey P proc chain ℓ_val X p c = e₀.s ∧
      (∀ e ∈ vXp P proc chain ℓ_val X p, e.x ∈ (subblock1 subs c).toFinset →
        e₀.stepIdx < e.stepIdx ∨ (e₀.stepIdx = e.stepIdx ∧ e₀.j ≤ e.j)) := by
  dsimp only
  set chain := scaleTreePartitionChain T P M
  set subs := childSubblocks (chain ℓ.succ) X
  have hℓ : 1 ≤ ℓ.val + 1 ∧ ℓ.val + 1 ≤ M := ⟨by omega, by omega⟩
  have hfin : (⟨ℓ.val + 1, Nat.lt_succ_of_le hℓ.2⟩ : Fin (M + 1)) = ℓ.succ := rfl
  have hc_Fp' := hc_Fp
  unfold promotedSubblockIndices at hc_Fp'
  simp only [hℓ, and_self, ↓reduceDIte, hfin, Finset.mem_filter] at hc_Fp'
  obtain ⟨hc_Icc, e_wit, he_vXp, he_x⟩ := hc_Fp'
  set cands := (vXp P proc chain (ℓ.val + 1) X p).filter
    (fun e => e.x ∈ (subblock1 subs c).toFinset)
  have hne_cands : cands.Nonempty := ⟨e_wit, Finset.mem_filter.mpr ⟨he_vXp, he_x⟩⟩
  let key : InternalPopRot → ℕ := fun e => e.stepIdx * (P + 1) + e.j
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := Finset.exists_min_image cands key hne_cands
  have hj_le_P : ∀ e ∈ cands, e.j ≤ P := by
    intro e he
    have he_rInt := (Solution.BucketB3PostEscape.Internal57.mem_vXp_props hValid proc ℓ X hX
      (Finset.mem_Icc.mp hp).1 (Finset.mem_Icc.mp hp).2 (Finset.mem_filter.mp he).1).1
    obtain ⟨hτ, b, _, _, hh, _, hjh, _, _, _⟩ :=
      (Solution.BucketB3PostEscape.Internal57.mem_rInt_iff proc e).mp he_rInt
    obtain ⟨ht_bst, ht_sub⟩ :=
      (Solution.BucketB3PostEscape.Internal57.proc_tree_bst_and_step_keys proc).1 e.stepIdx
        (le_of_lt hτ)
    have hnd : (leftSpine (proc.treeAt e.stepIdx)).Nodup :=
      (Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt ht_bst).nodup
    have hlen_ls : (leftSpine (proc.treeAt e.stepIdx)).length ≤ P := by
      calc (leftSpine (proc.treeAt e.stepIdx)).length
          = (leftSpine (proc.treeAt e.stepIdx)).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.Icc 1 P).card := Finset.card_le_card fun w hw => ht_sub
            ((Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _ w).mp
              (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine (List.mem_toFinset.mp hw)))
        _ = P := by rw [Nat.card_Icc]; omega
    have hsub_le : ∀ (xs : List ℕ) (t : ℕ), (takeThrough xs t).length ≤ xs.length := by
      intro xs t; induction xs with
      | nil => simp [takeThrough]
      | cons x r ih => simp only [takeThrough]; split_ifs <;> simp; omega
    have := hsub_le (leftSpine (proc.treeAt e.stepIdx)) b
    omega
  have he₀_lex : ∀ e ∈ cands, e₀.stepIdx < e.stepIdx ∨ (e₀.stepIdx = e.stepIdx ∧ e₀.j ≤ e.j) := by
    intro e he
    have hle := he₀_min e he
    have hj0 := hj_le_P e₀ he₀_mem
    have hje := hj_le_P e he
    dsimp only [key] at hle
    rcases lt_trichotomy e₀.stepIdx e.stepIdx with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [h] at hle; omega⟩
    · exfalso; have : (e.stepIdx + 1) * (P + 1) ≤ e₀.stepIdx * (P + 1) :=
        Nat.mul_le_mul_right _ h; nlinarith
  have he₀_lead : e₀ ∈ leadExitSet P proc chain (ℓ.val + 1) X p := by
    unfold leadExitSet
    simp only [hℓ, and_self, ↓reduceDIte, hfin, Finset.mem_biUnion]
    exact ⟨c, hc_Fp, Finset.mem_filter.mpr ⟨he₀_mem, he₀_lex⟩⟩
  obtain ⟨_, _, _, _, hsub_c, _, _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
  have hc_full : c ∈ Finset.Icc 1 subs.length :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hc_Icc).1; omega, (Finset.mem_Icc.mp hc_Icc).2⟩
  have huniq : ∀ e ∈ leadExitSet P proc chain (ℓ.val + 1) X p,
      e.x ∈ (subblock1 subs c).toFinset → e = e₀ := by
    intro e he hex
    have he_v := leadExitSet_sub_vXp proc chain (ℓ.val + 1) X p he
    have he_c : e ∈ cands := Finset.mem_filter.mpr ⟨he_v, hex⟩
    unfold leadExitSet at he
    simp only [hℓ, and_self, ↓reduceDIte, hfin, Finset.mem_biUnion] at he
    obtain ⟨b, hb_Fp, he_b⟩ := he
    obtain ⟨he_bf, he_min⟩ := Finset.mem_filter.mp he_b
    have hbc : b = c := by
      have hb_Icc : b ∈ Finset.Icc 1 subs.length := by
        unfold promotedSubblockIndices at hb_Fp
        simp only [hℓ, and_self, ↓reduceDIte, hfin, Finset.mem_filter] at hb_Fp
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hb_Fp.1).1; omega,
          (Finset.mem_Icc.mp hb_Fp.1).2⟩
      have h1 := ((hsub_c b hb_Icc).2.2.2.2.2 e.x (Finset.mem_filter.mp he_bf).2).1
      have h2 := ((hsub_c c hc_full).2.2.2.2.2 e.x hex).1
      exact h1.symm.trans h2
    subst hbc
    have h1 := he₀_lex e he_c
    have h2 := he_min e₀ he₀_mem
    have hs_eq : e.stepIdx = e₀.stepIdx := by omega
    have hj_eq : e.j = e₀.j := by omega
    have hr1 := (Solution.BucketB3PostEscape.Internal57.mem_vXp_props hValid proc ℓ X hX
      (Finset.mem_Icc.mp hp).1 (Finset.mem_Icc.mp hp).2 he_v).1
    have hr2 := (Solution.BucketB3PostEscape.Internal57.mem_vXp_props hValid proc ℓ X hX
      (Finset.mem_Icc.mp hp).1 (Finset.mem_Icc.mp hp).2 (Finset.mem_filter.mp he₀_mem).1).1
    exact Solution.BucketB3PostEscape.Internal56.rInt_ext_stepIdx_j proc hr1 hr2 hs_eq hj_eq
  have hpopKey : leadPopKey P proc chain (ℓ.val + 1) X p c = e₀.s := by
    unfold leadPopKey
    simp only [hℓ, and_self, ↓reduceDIte, hfin]
    have hsing : (leadExitSet P proc chain (ℓ.val + 1) X p).filter
        (fun e => e.x ∈ (subblock1 subs c).toFinset) = {e₀} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => huniq e h1 h2, fun h => h ▸ ⟨he₀_lead, (Finset.mem_filter.mp he₀_mem).2⟩⟩
    rw [hsing, Finset.sup_singleton]
  exact ⟨e₀, he₀_lead, (Finset.mem_filter.mp he₀_mem).1, (Finset.mem_filter.mp he₀_mem).2,
    hpopKey, fun e he hex => he₀_lex e (Finset.mem_filter.mpr ⟨he, hex⟩)⟩

private theorem spine_correspondence_v4 {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P)
    (ℓ : Fin M) (X : IntervalBlock) (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc)
    {p c_a : ℕ} (hp : p ∈ Finset.Icc 1
      ((childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1))
    (hca_Fp : c_a ∈ promotedSubblockIndices P proc (scaleTreePartitionChain T P M) (ℓ.val + 1) X p) :
    let chain := scaleTreePartitionChain T P M
    let subs := childSubblocks (chain ℓ.succ) X
    let ℓ_val := ℓ.val + 1
    let Sp := subblock1 subs p
    let idag := proc.popStepIdx (leadPopKey P proc chain ℓ_val X p c_a)
    let Bp := phaseBlockBST P proc chain ℓ_val X p idag
    let G_idag := phaseSummaryBST P proc chain ℓ_val X p idag
    let rc : ℕ → ℕ := fun c =>
      (Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp (subblock1 subs c)).getD 0
    proc.popStepIdx Sp.lo ≤ idag ∧ idag < tauEmpty proc Sp ∧
    (∃ e_a ∈ leadExitSet P proc chain ℓ_val X p,
      e_a ∈ vXp P proc chain ℓ_val X p ∧
      e_a ∈ proc.rInt ∧
      e_a.x ∈ (subblock1 subs c_a).toFinset ∧
      leadPopKey P proc chain ℓ_val X p c_a = e_a.s ∧
      e_a.stepIdx = idag ∧
      rc c_a = e_a.x ∧
      c_a ∈ leftSpine G_idag ∧
      (∀ e ∈ vXp P proc chain ℓ_val X p, e.x ∈ (subblock1 subs c_a).toFinset →
        idag ≤ e.stepIdx)) ∧
    (∀ c ∈ Finset.Icc c_a subs.length,
      rc c ∈ (subblock1 subs c).toFinset ∧
      subblockIndex1 subs (rc c) = c ∧
      (c ∈ leftSpine G_idag ↔ rc c ∈ leftSpine (proc.treeAt idag)) ∧
      (c ∈ leftSpine G_idag →
        ∀ z ∈ leftSpine (proc.treeAt idag), rc c < z → (subblock1 subs c).hi < z)) := by
  dsimp only
  set chain := scaleTreePartitionChain T P M
  set subs := childSubblocks (chain ℓ.succ) X
  set Sp := subblock1 subs p
  obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
  obtain ⟨hX1, _, hXP, _, hsub_c, hlt_idx, _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
  obtain ⟨e_a, hea_lead, hea_vXp, hea_x, hkey_a, hmin_a⟩ :=
    leadExit_unique_v4 hValid proc ℓ X hX hp hca_Fp
  obtain ⟨hea_rInt, hea_ge_s, hea_lt_tau, hp1_ba, hba_lt_qa, hqa_le_K, _, _, hSba_lt_y, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.mem_vXp_props hValid proc ℓ X hX hp1 hp2 hea_vXp
  have hℓ : 1 ≤ ℓ.val + 1 ∧ ℓ.val + 1 ≤ M := ⟨by omega, by omega⟩
  have hfin : (⟨ℓ.val + 1, Nat.lt_succ_of_le hℓ.2⟩ : Fin (M + 1)) = ℓ.succ := rfl
  have hca_Icc : c_a ∈ Finset.Icc (p + 1) subs.length := by
    have h' := hca_Fp; unfold promotedSubblockIndices at h'
    simp only [hℓ, and_self, ↓reduceDIte, hfin, Finset.mem_filter] at h'; exact h'.1
  have hba_eq : subblockIndex1 subs e_a.x = c_a :=
    ((hsub_c c_a (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hca_Icc).1; omega,
      (Finset.mem_Icc.mp hca_Icc).2⟩)).2.2.2.2.2 e_a.x hea_x).1
  obtain ⟨_, hpop, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.popStepIdx_and_insStep_props proc
  obtain ⟨hproc_inv, hproc_step⟩ :=
    Solution.BucketB3PostEscape.Internal57.proc_tree_bst_and_step_keys proc
  obtain ⟨hτ_r, b1, hop_a, hb1_a, _, hj1, hjh, hx_sub, hy_sub, hz_sub⟩ :=
    (Solution.BucketB3PostEscape.Internal57.mem_rInt_iff proc e_a).mp hea_rInt
  have hs_Icc : e_a.s ∈ Finset.Icc 1 P := by
    have hst := hproc_step e_a.stepIdx hτ_r; rw [hop_a] at hst
    exact (hproc_inv e_a.stepIdx (le_of_lt hτ_r)).2 hst.1
  have hea_step : e_a.stepIdx = proc.popStepIdx (leadPopKey P proc chain (ℓ.val + 1) X p c_a) := by
    rw [hkey_a]
    exact ((hpop e_a.s hs_Icc).2.2 e_a.stepIdx hτ_r).mp (by rw [List.getElem?_eq_getElem hτ_r, hop_a])
  set idag := proc.popStepIdx (leadPopKey P proc chain (ℓ.val + 1) X p c_a)
  have hidag_s : proc.popStepIdx Sp.lo ≤ idag := hea_step ▸ hea_ge_s
  have hidag_e : idag < tauEmpty proc Sp := hea_step ▸ hea_lt_tau
  obtain ⟨_, htau_le_tEnd, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.tauEmpty_window_bounds hValid proc ℓ X hX hp1 hp2
  obtain ⟨hBp_all, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.phaseBlockBST_props (@w_fact_3_3) hValid proc ℓ X hX
      hp1 hp2
  set Bp := phaseBlockBST P proc chain (ℓ.val + 1) X p idag
  set G_idag := phaseSummaryBST P proc chain (ℓ.val + 1) X p idag
  obtain ⟨hBp_bst, hBp_keys⟩ := hBp_all idag (le_of_lt (lt_of_lt_of_le hidag_e htau_le_tEnd))
  have hidag_len : idag < proc.steps.length := hea_step ▸ hτ_r
  obtain ⟨hext_bst, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.cartesianExt_isBST_and_keys proc (le_of_lt hidag_len)
  have hlaws := Solution.BucketB3PostEscape.Internal57.cartesianExt_step_laws proc hτ_r
  rw [hop_a] at hlaws
  rcases hlaws with ⟨b1', hb1', hb1'_ls, hls_ext, _, _, _⟩
  rw [hb1_a] at hb1'; injection hb1' with hb1_eq; subst hb1_eq
  rw [hea_step] at hls_ext
  set I_Xp : Set ℕ := {u : ℕ | Sp.hi < u ∧ u ≤ X.hi}
  have hSc_sub_I : ∀ c ∈ Finset.Icc (p + 1) subs.length, (subblock1 subs c).toSet ⊆ I_Xp := by
    intro c hc w hw
    have hc_b := Finset.mem_Icc.mp hc
    obtain ⟨_, _, _, _, hSchi_X, _⟩ := hsub_c c (Finset.mem_Icc.mpr ⟨by omega, hc_b.2⟩)
    have hlt := hlt_idx p c hp1 (by omega) hc_b.2
    change (subblock1 subs c).lo ≤ w ∧ w ≤ (subblock1 subs c).hi at hw
    change Sp.hi < (subblock1 subs c).lo at hlt
    change (subblock1 subs c).hi ≤ X.hi at hSchi_X
    exact ⟨lt_of_lt_of_le hlt hw.1, le_trans hw.2 hSchi_X⟩
  have hfb_some : ∀ c ∈ Finset.Icc (p + 1) subs.length,
      ∃ r, Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp (subblock1 subs c) = some r := by
    intro c hc
    have hc_b := Finset.mem_Icc.mp hc
    obtain ⟨_, _, _, hlo_hi, hhi_X, _⟩ := hsub_c c (Finset.mem_Icc.mpr ⟨by omega, hc_b.2⟩)
    have hlo_I := hSc_sub_I c hc ⟨le_rfl, hlo_hi⟩
    have hlo_B : (subblock1 subs c).lo ∈ Bp := by
      rw [Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset, hBp_keys, Finset.mem_Icc]
      exact ⟨hlo_I.1, hlo_I.2⟩
    apply Option.ne_none_iff_exists'.mp
    intro hn
    exact (Solution.BucketB3PostEscape.Internal57.firstInBlock?_eq_none_iff hBp_bst _).mp hn _
      hlo_B ⟨le_rfl, hlo_hi⟩
  -- Show `firstInBlock? Bp (subblock1 subs c_a) = some e_a.x`
  obtain ⟨ht_bst, _⟩ := hproc_inv e_a.stepIdx (le_of_lt hτ_r)
  obtain ⟨⟨suff_ls, hsuff_eq⟩, _, _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.takeThrough_props
      (Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt ht_bst) hb1'_ls
  have hls_ext_sub : leftSpine (cartesianExt proc idag) =
      takeThrough (leftSpine (proc.treeAt e_a.stepIdx)) b1 ++ suff_ls := by
    rw [hls_ext, ← hea_step, hsuff_eq]
  have hz_idx_lt := (List.getElem?_eq_some_iff.mp hz_sub).1
  have hx_ls_ext : (leftSpine (cartesianExt proc idag))[2 * e_a.j - 1]? = some e_a.x := by
    rw [hls_ext_sub, List.getElem?_append_left (by omega)]; exact hx_sub
  have hy_ls_ext : (leftSpine (cartesianExt proc idag))[(2 * e_a.j - 1) + 1]? = some e_a.y := by
    have : (2 * e_a.j - 1) + 1 = 2 * e_a.j := by omega
    rw [this, hls_ext_sub, List.getElem?_append_left (by omega)]; exact hy_sub
  have hfb_ext_xa := Solution.BucketB3PostEscape.Internal57.firstInBlock?_of_leftSpine_next_gt
    hext_bst hx_ls_ext hy_ls_ext (Finset.mem_Icc.mp hea_x) (by rwa [hba_eq] at hSba_lt_y)
  have hfb_Bp_xa :
      Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp (subblock1 subs c_a) = some e_a.x := by
    rw [← Solution.BucketB3PostEscape.Internal57.treeRootKey?_restrictTree_eq_firstInBlock? hBp_bst,
        ← Solution.BucketB3PostEscape.Internal57.treeRootKey?_restrictTree_eq_firstInBlock? hext_bst,
        Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X p idag,
        Solution.BucketB3PostEscape.Internal57.restrictTree_restrictTree_of_subset (@w_fact_3_3)
          hext_bst (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)
          (hSc_sub_I c_a hca_Icc)] at *
    exact hfb_ext_xa
  have hxa_ls_ext : e_a.x ∈ leftSpine (cartesianExt proc idag) := List.mem_of_getElem? hx_ls_ext
  have hxa_I : e_a.x ∈ I_Xp := hSc_sub_I c_a hca_Icc (Finset.mem_Icc.mp hea_x)
  have hxa_ls_Bp : e_a.x ∈ leftSpine Bp := by
    rw [show Bp = restrictTree (cartesianExt proc idag) I_Xp from
      Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X p idag]
    exact Solution.BucketB3PostEscape.Internal57.mem_leftSpine_restrictTree hext_bst
      (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _) hxa_ls_ext hxa_I
  obtain ⟨hLCA_sum, _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.summary_bst_and_keys_of_blockBST
      (@w_fact_3_3) hValid ℓ X hX hp1 hp2 hBp_bst hBp_keys
  have hp_len : p ≤ subs.length := by omega
  have hxa_sum : e_a.x ∈ (preorderSummarySet Bp (subs.drop p) 1 : Set ℕ) :=
    (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hBp_bst _ e_a.x).mpr
      ⟨subblock1 subs c_a,
        (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len _).mpr
          ⟨c_a, hca_Icc, rfl⟩,
        hfb_Bp_xa⟩
  have hG_eq : G_idag = (preorderSummaryBST Bp (subs.drop p) 1).map (subblockIndex1 subs) :=
    Solution.BucketB3PostEscape.Internal57.phaseSummaryBST_eq proc chain ℓ X p idag
  have hca_ls_G : c_a ∈ leftSpine G_idag := by
    rw [hG_eq, Solution.BucketB3PostEscape.Internal57.leftSpine_map, ← hba_eq]
    exact List.mem_map_of_mem
      (Solution.BucketB3PostEscape.Internal57.mem_leftSpine_restrictTree hBp_bst hLCA_sum
        hxa_ls_Bp hxa_sum)
  refine ⟨hidag_s, hidag_e,
    ⟨e_a, hea_lead, hea_vXp, hea_rInt, hea_x, hkey_a, hea_step,
      by simp [hfb_Bp_xa], hca_ls_G,
      fun e he hex => by
        rw [← hea_step]
        rcases hmin_a e he hex with h | ⟨h, _⟩ <;> omega⟩, ?_⟩
  intro c hc_caK
  have hc_b := Finset.mem_Icc.mp hc_caK
  have hc_pK : c ∈ Finset.Icc (p + 1) subs.length :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hca_Icc).1; omega, hc_b.2⟩
  have hc_1K : c ∈ Finset.Icc 1 subs.length :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hca_Icc).1; omega, hc_b.2⟩
  obtain ⟨r, hr_eq⟩ := hfb_some c hc_pK
  have hrc_eq : (Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp
      (subblock1 subs c)).getD 0 = r := by simp [hr_eq]
  rw [hrc_eq]
  obtain ⟨hr_Bp, hr_Sc⟩ := Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hr_eq
  have hr_Fin : r ∈ (subblock1 subs c).toFinset := Finset.mem_Icc.mpr hr_Sc
  have hr_idx : subblockIndex1 subs r = c := ((hsub_c c hc_1K).2.2.2.2.2 r hr_Fin).1
  have hr_sum : r ∈ (preorderSummarySet Bp (subs.drop p) 1 : Set ℕ) :=
    (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hBp_bst _ r).mpr
      ⟨subblock1 subs c,
        (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len _).mpr ⟨c, hc_pK, rfl⟩,
        hr_eq⟩
  have hls_iff : c ∈ leftSpine G_idag ↔ r ∈ leftSpine (proc.treeAt idag) := by
    constructor
    · intro hc_ls
      rw [hG_eq, Solution.BucketB3PostEscape.Internal57.leftSpine_map, List.mem_map] at hc_ls
      obtain ⟨w, hw_ls, hw_idx⟩ := hc_ls
      have hw_sum : w ∈ preorderSummarySet Bp (subs.drop p) 1 :=
        ((w_fact_3_3 Bp _ hBp_bst hLCA_sum).1.2 w).mp
          (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hw_ls) |>.2
      obtain ⟨C, hC, hfb_w⟩ :=
        (Solution.BucketB3PostEscape.Internal57.mem_preorderSummarySet_one_iff hBp_bst _ w).mp hw_sum
      obtain ⟨c', hc', rfl⟩ :=
        (Solution.BucketB3PostEscape.Internal57.remBlocks_mem_iff ℓ X hp_len C).mp hC
      have hc'_eq : c' = c := by
        have h1 := ((hsub_c c' (Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hc').1; omega, (Finset.mem_Icc.mp hc').2⟩)).2.2.2.2.2 w
          (Finset.mem_Icc.mpr (Solution.BucketB3PostEscape.Internal57.firstInBlock?_mem hfb_w).2)).1
        exact h1.symm.trans hw_idx
      rw [hc'_eq] at hfb_w
      rw [hr_eq] at hfb_w; injection hfb_w with hrw; subst hrw
      have hxa_le_r : e_a.x ≤ r := by
        rcases eq_or_lt_of_le hc_b.1 with heq | hlt_ca
        · rw [← heq] at hr_eq; rw [hfb_Bp_xa] at hr_eq; injection hr_eq with h; omega
        · have hlt_cc : (subblock1 subs c_a).hi < (subblock1 subs c).lo :=
            hlt_idx c_a c (by have := (Finset.mem_Icc.mp hca_Icc).1; omega) hlt_ca hc_b.2
          have h1 : e_a.x ≤ (subblock1 subs c_a).hi := (Finset.mem_Icc.mp hea_x).2
          have h2 : (subblock1 subs c).lo ≤ r := (Finset.mem_Icc.mp hr_Fin).1
          omega
      have hr_ls_Bp : r ∈ leftSpine Bp :=
        mem_leftSpine_of_restrictTree_ge hBp_bst hLCA_sum hxa_ls_Bp hxa_sum hw_ls hxa_le_r
      rw [show Bp = restrictTree (cartesianExt proc idag) I_Xp from
        Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X p idag] at hr_ls_Bp
      rw [← hls_ext]
      exact mem_leftSpine_of_restrictTree_ge hext_bst
        (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)
        hxa_ls_ext hxa_I hr_ls_Bp hxa_le_r
    · intro hr_ls
      rw [← hls_ext] at hr_ls
      have hr_ls_Bp : r ∈ leftSpine Bp := by
        rw [show Bp = restrictTree (cartesianExt proc idag) I_Xp from
          Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X p idag]
        exact Solution.BucketB3PostEscape.Internal57.mem_leftSpine_restrictTree hext_bst
          (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)
          hr_ls (hSc_sub_I c hc_pK hr_Sc)
      rw [hG_eq, Solution.BucketB3PostEscape.Internal57.leftSpine_map, ← hr_idx]
      exact List.mem_map_of_mem
        (Solution.BucketB3PostEscape.Internal57.mem_leftSpine_restrictTree hBp_bst hLCA_sum
          hr_ls_Bp hr_sum)
  refine ⟨hr_Fin, hr_idx, hls_iff, fun _ z hz_ls hrz => ?_⟩
  by_cases hz_X : z ≤ X.hi
  · have hr_I := hSc_sub_I c hc_pK hr_Sc
    have hz_ls_Bp : z ∈ leftSpine Bp := by
      rw [show Bp = restrictTree (cartesianExt proc idag) I_Xp from
        Solution.BucketB3PostEscape.Internal57.phaseBlockBST_eq proc chain ℓ X p idag]
      exact Solution.BucketB3PostEscape.Internal57.mem_leftSpine_restrictTree hext_bst
        (Solution.BucketB3PostEscape.Internal57.isLCAClosed_interval_oc _ _ _)
        (hls_ext.symm ▸ hz_ls) ⟨lt_trans hr_I.1 hrz, hz_X⟩
    exact firstInBlock?_leftSpine_lt_hi hBp_bst hr_eq hz_ls_Bp hrz
  · have hhi : (subblock1 subs c).hi ≤ X.hi := (hsub_c c hc_1K).2.2.2.2.1; omega

private def upperSpineSetV4 {P : ℕ} (proc : FoldedPopProcess P) (τ : ℕ) : Set ℕ :=
  match proc.b1At τ with
  | none => ∅
  | some b => {v : ℕ | v ∈ leftSpine (proc.treeAt τ) ∧ b ≤ v}

private theorem nextOnSpine_props :
    ∀ {xs : List ℕ} {b : ℕ}, xs.Pairwise (· < ·) → b ∈ xs →
      (∀ b₂, nextOnSpine xs b = some b₂ → b < b₂ ∧ b₂ ∈ xs ∧ ∀ v ∈ xs, b < v → b₂ ≤ v) ∧
      (nextOnSpine xs b = none → ∀ v ∈ xs, v ≤ b)
  | [], _, _, hb => by cases hb
  | [x], b, _, hb => by
    simp only [List.mem_singleton] at hb; subst hb
    exact ⟨fun _ h => by simp [nextOnSpine] at h, fun _ v hv => by simp at hv; omega⟩
  | x :: y :: rest, b, hpw, hb => by
    obtain ⟨hx_lt, htail⟩ := List.pairwise_cons.mp hpw
    have hxy : x < y := hx_lt y List.mem_cons_self
    by_cases hxb : x = b
    · subst hxb
      simp only [nextOnSpine, ↓reduceIte]
      refine ⟨fun b₂ heq => ?_, fun h => by simp at h⟩
      injection heq with h; subst h
      refine ⟨hxy, List.mem_cons_of_mem _ List.mem_cons_self, fun v hv hxv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hvr
      · omega
      · rcases List.mem_cons.mp hvr with rfl | hvr'
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp htail).1 v hvr')
    · simp only [nextOnSpine, hxb, ↓reduceIte]
      have hb_tl : b ∈ y :: rest := by
        rcases List.mem_cons.mp hb with rfl | h
        · exact absurd rfl hxb
        · exact h
      obtain ⟨h1, h2⟩ := nextOnSpine_props htail hb_tl
      refine ⟨fun b₂ heq => ?_, fun hn v hv => ?_⟩
      · obtain ⟨hbb2, hb2_mem, hmin⟩ := h1 b₂ heq
        refine ⟨hbb2, List.mem_cons_of_mem _ hb2_mem, fun v hv hbv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hvr
        · have := hx_lt b hb_tl; omega
        · exact hmin v hvr hbv
      · rcases List.mem_cons.mp hv with rfl | hvr
        · exact le_of_lt (hx_lt b hb_tl)
        · exact h2 hn v hvr

private theorem mem_leftSpine_modifyLeftAt_push {t : BinaryTree ℕ} (ht : t.IsBST)
    {b w : ℕ} (hb : b ∈ leftSpine t) (hwt : ∀ k ∈ t, w < k) (v : ℕ) (hvw : v ≠ w) :
    v ∈ leftSpine (modifyLeftAt t b (fun L1 => .node w .nil L1)) ↔ v ∈ leftSpine t ∧ b ≤ v := by
  induction t with
  | nil => simp [leftSpine] at hb
  | node k l r ihl _ =>
    obtain ⟨hl_bst, _, hlt, _⟩ :=
      (Solution.BucketB3PostEscape.Internal57.isBST_node_iff k l r).mp ht
    simp only [leftSpine, List.mem_append, List.mem_singleton] at hb
    rcases hb with hbl | rfl
    · have hbk : b < k := hlt b (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hbl)
      simp only [modifyLeftAt, hbk, ↓reduceIte, leftSpine, List.mem_append, List.mem_singleton]
      rw [ihl hl_bst hbl (fun z hz => hwt z (.left hz))]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨Or.inl h1, h2⟩
        · exact ⟨Or.inr rfl, le_of_lt hbk⟩
      · rintro ⟨h1 | rfl, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr rfl
    · simp only [modifyLeftAt, lt_irrefl, ↓reduceIte, leftSpine, List.mem_append,
        List.mem_singleton, List.nil_append]
      constructor
      · rintro (rfl | rfl)
        · exact absurd rfl hvw
        · exact ⟨Or.inr rfl, le_rfl⟩
      · rintro ⟨hvl | rfl, hkv⟩
        · have := hlt v (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hvl); omega
        · exact Or.inr rfl

private theorem foldl_mem_leftSpine_of_lt {pairs : List (ℕ × ℕ)} {t : BinaryTree ℕ} (ht : t.IsBST)
    {v : ℕ} (hall : ∀ pr ∈ pairs, pr.2 < v) :
    v ∈ leftSpine (pairs.foldl (fun acc pr => rotateRightEdge acc pr.1 pr.2) t) ↔
      v ∈ leftSpine t := by
  induction pairs generalizing t with
  | nil => exact Iff.rfl
  | cons pr rest ih =>
    simp only [List.foldl_cons]
    have hpr : pr.2 < v := hall pr List.mem_cons_self
    rw [ih (Solution.BucketB3PostEscape.Internal57.rotateRightEdge_isBST ht pr.1 pr.2)
          (fun q hq => hall q (List.mem_cons_of_mem _ hq))]
    exact ⟨mem_leftSpine_of_rotateRightEdge t ht pr.1 pr.2 v,
           fun h => mem_leftSpine_rotateRightEdge_ne t pr.1 pr.2 v h (by omega)⟩

private theorem mem_leftSpine_spliceMin_gt {t : BinaryTree ℕ} (ht : t.IsBST) (hne : t ≠ .nil)
    {s b v : ℕ} (hmin : t.minKey? = some s) (hb : b ∈ leftSpine t) (hsb : s < b) (hbv : b ≤ v) :
    v ∈ leftSpine (spliceMin t) ↔ v ∈ leftSpine t := by
  obtain ⟨pref, hls⟩ := Solution.BucketB3PostEscape.Internal57.leftSpine_spliceMin_suffix t hne
  have hsp_bst := (Solution.BucketB3PostEscape.Internal57.spliceMin_spec ht hmin).1
  have hpw_sp := Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt hsp_bst
  have hhead : (leftSpine t).head? = some s := by
    rw [Solution.BucketB3PostEscape.Internal57.head?_leftSpine_eq_minKey? ht, hmin]
  cases hlt_eq : leftSpine t with
  | nil => rw [hlt_eq] at hhead; simp at hhead
  | cons hd tl =>
    rw [hlt_eq] at hhead hb hls; injection hhead with hds; subst hds
    simp only [List.tail_cons] at hls
    have hb_tl : b ∈ tl := by
      rcases List.mem_cons.mp hb with rfl | h
      · omega
      · exact h
    rw [hls, List.mem_append, List.mem_cons]
    constructor
    · rintro (hpref | htl)
      · exfalso
        rw [hls] at hpw_sp
        have hlt_b := (List.pairwise_append.mp hpw_sp).2.2 v hpref b hb_tl
        omega
      · exact Or.inr htl
    · rintro (rfl | htl)
      · omega
      · exact Or.inr htl

private theorem upperSpineSet_transition_v4 {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P)
    (ℓ : Fin M) (X : IntervalBlock) (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc)
    {p : ℕ} (hp : p ∈ Finset.Icc 1
      ((childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1))
    {τ₁ τ₂ v : ℕ}
    (hτ₁_s : proc.popStepIdx
      (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p).lo ≤ τ₁)
    (hτ_le : τ₁ ≤ τ₂)
    (hτ₂_e : τ₂ < tauEmpty proc
      (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p))
    (hv_gt : (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p).hi < v) :
    let subs := childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X
    let Sp := subblock1 subs p
    (v ∉ upperSpineSetV4 proc τ₁ → v ∈ upperSpineSetV4 proc τ₂ →
      ∃ τ ∈ Finset.Ico τ₁ τ₂, ∃ s' ∈ Sp.toFinset, ∃ b : ℕ,
        proc.steps[τ]? = some (.pop s') ∧
        proc.b1At τ = some b ∧
        let sub := takeThrough (leftSpine (proc.treeAt τ)) b
        let k := sub.length - 1
        let h := (k - 1) / 2
        k = 2 * h + 2 ∧ sub[2 * h + 1]? = some v) ∧
    (v ∈ upperSpineSetV4 proc τ₁ → v ∉ upperSpineSetV4 proc τ₂ →
      ∃ τ ∈ Finset.Ico τ₁ τ₂,
        (proc.steps[τ]? = some .shift ∧ proc.b1At τ = some v) ∨
        (∃ u, proc.steps[τ]? = some (.upperRot u v))) := by
  dsimp only
  set subs := childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X
  set Sp := subblock1 subs p
  set tStart := proc.popStepIdx Sp.lo
  set tEmpty := tauEmpty proc Sp
  obtain ⟨_, hsmax_le, _, htEmpty_len, haw⟩ := active_window_basic hValid proc ℓ X hX hp
  obtain ⟨hbst_all, _⟩ := Solution.BucketB3PostEscape.Internal57.proc_tree_bst_and_step_keys proc
  have one_step : ∀ τ, tStart ≤ τ → τ + 1 < tEmpty →
      (v ∉ upperSpineSetV4 proc τ → v ∈ upperSpineSetV4 proc (τ + 1) →
        ∃ s' ∈ Sp.toFinset, ∃ b : ℕ,
          proc.steps[τ]? = some (.pop s') ∧
          proc.b1At τ = some b ∧
          let sub := takeThrough (leftSpine (proc.treeAt τ)) b
          let k := sub.length - 1
          let h := (k - 1) / 2
          k = 2 * h + 2 ∧ sub[2 * h + 1]? = some v) ∧
      (v ∈ upperSpineSetV4 proc τ → v ∉ upperSpineSetV4 proc (τ + 1) →
        (proc.steps[τ]? = some .shift ∧ proc.b1At τ = some v) ∨
        (∃ u, proc.steps[τ]? = some (.upperRot u v))) := by
    intro τ hτ_s hτ1_e
    have hτ_e : τ < tEmpty := by omega
    have hτ_len : τ < proc.steps.length := lt_of_lt_of_le hτ_e htEmpty_len
    obtain ⟨_, ht_ne, _, hpush_lt, hpop_Sp⟩ := haw τ hτ_s hτ_e
    have hτ1_s : tStart ≤ τ + 1 := Nat.le_succ_of_le hτ_s
    obtain ⟨_, ht1_ne, _, _, _⟩ := haw (τ + 1) hτ1_s hτ1_e
    obtain ⟨ht_bst, _⟩ := hbst_all τ (le_of_lt hτ_len)
    have hpw_ls := Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt ht_bst
    obtain ⟨hval, hst⟩ := Solution.BucketB3PostEscape.Internal57.proc_step_at proc hτ_len
    have ht1_eq : proc.treeAt (τ + 1) = ((proc.steps[τ]'hτ_len).step (proc.stateAt τ)).1 :=
      congrArg Prod.fst hst
    have hb1_eq : proc.b1At (τ + 1) = ((proc.steps[τ]'hτ_len).step (proc.stateAt τ)).2 :=
      congrArg Prod.snd hst
    cases hop : proc.steps[τ]'hτ_len with
    | push w =>
      have hop_some : proc.steps[τ]? = some (.push w) := by
        rw [List.getElem?_eq_getElem hτ_len, hop]
      have hw_lt_v : w < v := lt_of_lt_of_le (hpush_lt w hop_some) (le_trans hsmax_le (le_of_lt hv_gt))
      rw [hop] at hval ht1_eq hb1_eq
      rcases hval with ⟨_, _, hlt_all, hnil_iff, hb_ls⟩
      cases hb : (proc.stateAt τ).2 with
      | none => exact absurd (hnil_iff.mpr hb) ht_ne
      | some b =>
        simp only [FoldedOp.step, hb] at ht1_eq hb1_eq
        have hiff : v ∈ upperSpineSetV4 proc (τ + 1) ↔ v ∈ upperSpineSetV4 proc τ := by
          simp only [upperSpineSetV4, hb1_eq, ht1_eq,
            show proc.b1At τ = some b from hb, Set.mem_ofPred_eq, le_of_lt hw_lt_v, and_true]
          exact mem_leftSpine_modifyLeftAt_push ht_bst (hb_ls b hb) hlt_all v (by omega)
        exact ⟨fun h1 h2 => absurd (hiff.mp h2) h1, fun h1 h2 => absurd (hiff.mpr h1) h2⟩
    | shift =>
      rw [hop] at hval ht1_eq hb1_eq
      rcases hval with ⟨b, hb, hb_ls, _⟩
      simp only [FoldedOp.step, hb] at ht1_eq hb1_eq
      change proc.treeAt (τ + 1) = proc.treeAt τ at ht1_eq
      change proc.b1At (τ + 1) = nextOnSpine (leftSpine (proc.treeAt τ)) b at hb1_eq
      obtain ⟨hnext_some, hnext_none⟩ := nextOnSpine_props hpw_ls hb_ls
      have hU_τ : v ∈ upperSpineSetV4 proc τ ↔ v ∈ leftSpine (proc.treeAt τ) ∧ b ≤ v := by
        unfold upperSpineSetV4; rw [show proc.b1At τ = some b from hb]; rfl
      refine ⟨fun hnot hin => ?_, fun hin hnot => ?_⟩
      · exfalso
        unfold upperSpineSetV4 at hin
        rw [hb1_eq, ht1_eq] at hin
        cases hn : nextOnSpine (leftSpine (proc.treeAt τ)) b with
        | none => rw [hn] at hin; exact hin
        | some b₂ =>
          rw [hn] at hin
          exact hnot (hU_τ.mpr ⟨hin.1, le_trans (le_of_lt (hnext_some b₂ hn).1) hin.2⟩)
      · left
        refine ⟨by rw [List.getElem?_eq_getElem hτ_len, hop], ?_⟩
        rw [show proc.b1At τ = some b from hb]
        congr 1
        obtain ⟨hv_ls, hbv⟩ := hU_τ.mp hin
        by_contra hne
        have hlt_bv : b < v := lt_of_le_of_ne hbv hne
        cases hn : nextOnSpine (leftSpine (proc.treeAt τ)) b with
        | none => have := hnext_none hn v hv_ls; omega
        | some b₂ =>
          have hb2_le := (hnext_some b₂ hn).2.2 v hv_ls hlt_bv
          apply hnot; unfold upperSpineSetV4; rw [hb1_eq, ht1_eq, hn]
          exact ⟨hv_ls, hb2_le⟩
    | upperRot u v' =>
      rw [hop] at hval ht1_eq hb1_eq
      rcases hval with ⟨b, _, hb, _, _, _, _, _, _, _, _⟩
      simp only [FoldedOp.step] at ht1_eq hb1_eq
      have hU_τ : v ∈ upperSpineSetV4 proc τ ↔ v ∈ leftSpine (proc.treeAt τ) ∧ b ≤ v := by
        unfold upperSpineSetV4; rw [show proc.b1At τ = some b from hb]; rfl
      have hU_τ1 : v ∈ upperSpineSetV4 proc (τ + 1) ↔
          v ∈ leftSpine (rotateRightEdge (proc.treeAt τ) u v') ∧ b ≤ v := by
        unfold upperSpineSetV4; rw [hb1_eq, show (proc.stateAt τ).2 = some b from hb, ht1_eq]; rfl
      refine ⟨fun hnot hin => ?_, fun hin hnot => ?_⟩
      · exfalso
        obtain ⟨hv1, hbv⟩ := hU_τ1.mp hin
        exact hnot (hU_τ.mpr ⟨mem_leftSpine_of_rotateRightEdge _ ht_bst u v' v hv1, hbv⟩)
      · right
        obtain ⟨hv_ls, hbv⟩ := hU_τ.mp hin
        have hvv' : v = v' := by
          by_contra hne
          exact hnot (hU_τ1.mpr ⟨mem_leftSpine_rotateRightEdge_ne _ u v' v hv_ls hne, hbv⟩)
        subst hvv'
        exact ⟨u, by rw [List.getElem?_eq_getElem hτ_len, hop]⟩
    | pop s' =>
      have hop_some : proc.steps[τ]? = some (.pop s') := by
        rw [List.getElem?_eq_getElem hτ_len, hop]
      have hs'_Sp : s' ∈ Sp.toFinset := hpop_Sp s' hop_some
      have hs'_lt_v : s' < v := lt_of_le_of_lt (Finset.mem_Icc.mp hs'_Sp).2 hv_gt
      rw [hop] at hval ht1_eq hb1_eq
      rcases hval with ⟨b, _, hmin, hb, hb_ls⟩
      set sub := takeThrough (leftSpine (proc.treeAt τ)) b
      set k := sub.length - 1
      set h := (k - 1) / 2
      obtain ⟨hpref_sub, hne_sub, hpw_sub, hhead_sub, hlast_sub, hmem_sub⟩ :=
        Solution.BucketB3PostEscape.Internal57.takeThrough_props hpw_ls hb_ls
      have hhead_ls : (leftSpine (proc.treeAt τ)).head? = some s' := by
        rw [Solution.BucketB3PostEscape.Internal57.head?_leftSpine_eq_minKey? ht_bst]
        exact hmin
      have hU_τ : v ∈ upperSpineSetV4 proc τ ↔ v ∈ leftSpine (proc.treeAt τ) ∧ b ≤ v := by
        unfold upperSpineSetV4; rw [show proc.b1At τ = some b from hb]; rfl
      simp only [FoldedOp.step, hb] at ht1_eq hb1_eq
      by_cases hk0 : k = 0
      · simp only [show (takeThrough (leftSpine (proc.stateAt τ).1) b).length - 1 = 0 from hk0,
          ↓reduceIte] at ht1_eq hb1_eq
        have hsub_len1 : sub.length = 1 := by
          change sub ≠ [] at hne_sub
          have hpos := List.length_pos_of_ne_nil hne_sub
          dsimp only [k] at hk0; omega
        have hbs' : b = s' := by
          change sub.head? = (leftSpine (proc.treeAt τ)).head? at hhead_sub
          change sub.getLast? = some b at hlast_sub
          cases hsub : sub with
          | nil => exact absurd hsub hne_sub
          | cons hd tl =>
            rw [hsub] at hsub_len1 hhead_sub hlast_sub
            have htl : tl = [] := List.eq_nil_of_length_eq_zero (by
              simp only [List.length_cons] at hsub_len1; omega)
            subst htl; rw [hhead_ls] at hhead_sub
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead_sub hlast_sub
            omega
        rw [hbs'] at hb1_eq hb_ls hU_τ
        change proc.treeAt (τ + 1) = spliceMin (proc.treeAt τ) at ht1_eq
        have ht0_ne : spliceMin (proc.treeAt τ) ≠ .nil := by rwa [← ht1_eq]
        change proc.b1At (τ + 1) =
          (if spliceMin (proc.treeAt τ) = .nil then none
           else nextOnSpine (leftSpine (proc.treeAt τ)) s') at hb1_eq
        simp only [ht0_ne, ↓reduceIte] at hb1_eq
        obtain ⟨hnext_some, hnext_none⟩ := nextOnSpine_props hpw_ls hb_ls
        refine ⟨fun hnot hin => ?_, fun hin hnot => ?_⟩
        · exfalso
          unfold upperSpineSetV4 at hin; rw [hb1_eq, ht1_eq] at hin
          cases hn : nextOnSpine (leftSpine (proc.treeAt τ)) s' with
          | none => rw [hn] at hin; exact hin
          | some b₂ =>
            rw [hn] at hin
            obtain ⟨hs'b2, hb2_ls, _⟩ := hnext_some b₂ hn
            have hv_ls := (mem_leftSpine_spliceMin_gt ht_bst ht_ne hmin hb2_ls hs'b2 hin.2).mp hin.1
            exact hnot (hU_τ.mpr ⟨hv_ls, le_of_lt hs'_lt_v⟩)
        · exfalso
          obtain ⟨hv_ls, _⟩ := hU_τ.mp hin
          cases hn : nextOnSpine (leftSpine (proc.treeAt τ)) s' with
          | none => have := hnext_none hn v hv_ls; omega
          | some b₂ =>
            obtain ⟨hs'b2, hb2_ls, hb2_min⟩ := hnext_some b₂ hn
            have hb2_le_v := hb2_min v hv_ls hs'_lt_v
            apply hnot; unfold upperSpineSetV4; rw [hb1_eq, ht1_eq, hn]
            exact ⟨(mem_leftSpine_spliceMin_gt ht_bst ht_ne hmin hb2_ls hs'b2 hb2_le_v).mpr hv_ls,
              hb2_le_v⟩
      · have hne0 : ¬ (takeThrough (leftSpine (proc.stateAt τ).1) b).length - 1 = 0 := hk0
        simp only [hne0, ↓reduceIte] at ht1_eq hb1_eq
        set pairs := (adjacentPairs sub.tail).take h
        have hsp_bst := (Solution.BucketB3PostEscape.Internal57.spliceMin_spec ht_bst hmin).1
        have hpairs_lt : ∀ pr ∈ pairs, ∃ j, j ≤ 2 * h ∧ sub[j]? = some pr.2 := by
          intro pr hpr
          have hadj : ∀ (m : ℕ) (xs : List ℕ) (q : ℕ × ℕ),
              q ∈ (adjacentPairs xs).take m → ∃ i, i < 2 * m ∧ xs[i]? = some q.2 := by
            intro m; induction m with
            | zero => intro _ _ h; simp at h
            | succ m ihm =>
              intro xs q hq
              cases xs with
              | nil => simp [adjacentPairs] at hq
              | cons a xs' =>
                cases xs' with
                | nil => simp [adjacentPairs] at hq
                | cons a' rest =>
                  simp only [adjacentPairs, List.take_succ_cons, List.mem_cons] at hq
                  rcases hq with rfl | hrest
                  · exact ⟨1, by omega, rfl⟩
                  · obtain ⟨i, hi, hget⟩ := ihm rest q hrest
                    exact ⟨i + 2, by omega, by simpa using hget⟩
          obtain ⟨i, hi, hget⟩ := hadj h sub.tail pr hpr
          cases hsub : sub with
          | nil => exact absurd hsub hne_sub
          | cons hd tl =>
            rw [hsub] at hget; exact ⟨i + 1, by omega, by simpa using hget⟩
        have hb_at_k : sub[k]? = some b := by
          have := @List.getLast?_eq_getElem? _ sub
          rw [hlast_sub] at this; exact this.symm
        have hs'_lt_b : s' < b := by
          have h0 : sub[0]? = some s' := by
            rw [← List.head?_eq_getElem?, hhead_sub, hhead_ls]
          obtain ⟨h0_lt, h0_eq⟩ := List.getElem?_eq_some_iff.mp h0
          obtain ⟨hk_lt, hk_eq⟩ := List.getElem?_eq_some_iff.mp hb_at_k
          have := List.pairwise_iff_getElem.mp hpw_sub 0 k h0_lt hk_lt (by omega)
          rwa [h0_eq, hk_eq] at this
        have hpairs_lt_b : ∀ pr ∈ pairs, pr.2 < b := by
          intro pr hpr
          obtain ⟨j, hj_le, hj_eq⟩ := hpairs_lt pr hpr
          obtain ⟨hj_lt, hj_val⟩ := List.getElem?_eq_some_iff.mp hj_eq
          obtain ⟨hk_lt, hk_val⟩ := List.getElem?_eq_some_iff.mp hb_at_k
          have : 2 * h < k := by dsimp [h]; omega
          have := List.pairwise_iff_getElem.mp hpw_sub j k hj_lt hk_lt (by omega)
          rwa [hj_val, hk_val] at this
        have hge_b_iff : b ≤ v →
            (v ∈ leftSpine (proc.treeAt (τ + 1)) ↔ v ∈ leftSpine (proc.treeAt τ)) := by
          intro hbv
          rw [ht1_eq]
          change v ∈ leftSpine (pairs.foldl _ (spliceMin (proc.treeAt τ))) ↔ _
          rw [foldl_mem_leftSpine_of_lt hsp_bst (fun pr hpr => lt_of_lt_of_le (hpairs_lt_b pr hpr) hbv)]
          exact mem_leftSpine_spliceMin_gt ht_bst ht_ne hmin hb_ls hs'_lt_b hbv
        by_cases hkeven : k = 2 * h + 2
        · have hidx_v2h1 : 2 * h + 1 < sub.length := by omega
          set u := sub[2 * h + 1]'hidx_v2h1
          have hb1_u : proc.b1At (τ + 1) = some u := by
            rw [hb1_eq]
            change (if k = 2 * h + 2 then sub[2 * h + 1]? else some b) = some u
            simp only [hkeven, ↓reduceIte, List.getElem?_eq_getElem hidx_v2h1, u]
          have hu_lt_b : u < b := by
            obtain ⟨hk_lt, hk_val⟩ := List.getElem?_eq_some_iff.mp hb_at_k
            have := List.pairwise_iff_getElem.mp hpw_sub (2 * h + 1) k hidx_v2h1 hk_lt (by omega)
            rwa [hk_val] at this
          have hs'_lt_u : s' < u := by
            have h0 : sub[0]? = some s' := by
              rw [← List.head?_eq_getElem?, hhead_sub, hhead_ls]
            obtain ⟨h0_lt, h0_eq⟩ := List.getElem?_eq_some_iff.mp h0
            have := List.pairwise_iff_getElem.mp hpw_sub 0 (2 * h + 1) h0_lt hidx_v2h1 (by omega)
            rwa [h0_eq] at this
          have hu_ls : u ∈ leftSpine (proc.treeAt τ) :=
            ((hmem_sub u).mp (List.getElem_mem hidx_v2h1)).1
          have hpairs_lt_u : ∀ pr ∈ pairs, pr.2 < u := by
            intro pr hpr
            obtain ⟨j, hj_le, hj_eq⟩ := hpairs_lt pr hpr
            obtain ⟨hj_lt, hj_val⟩ := List.getElem?_eq_some_iff.mp hj_eq
            have := List.pairwise_iff_getElem.mp hpw_sub j (2 * h + 1) hj_lt hidx_v2h1 (by omega)
            rwa [hj_val] at this
          refine ⟨fun hnot hin => ?_, fun hin hnot => ?_⟩
          · unfold upperSpineSetV4 at hin; rw [hb1_u] at hin
            obtain ⟨hv_ls1, huv⟩ := hin
            have hv_ls : v ∈ leftSpine (proc.treeAt τ) := by
              rw [ht1_eq] at hv_ls1
              change v ∈ leftSpine (pairs.foldl _ (spliceMin (proc.treeAt τ))) at hv_ls1
              rw [foldl_mem_leftSpine_of_lt hsp_bst
                (fun pr hpr => lt_of_lt_of_le (hpairs_lt_u pr hpr) huv)] at hv_ls1
              exact (mem_leftSpine_spliceMin_gt ht_bst ht_ne hmin hu_ls hs'_lt_u huv).mp hv_ls1
            have hv_lt_b : v < b := by
              by_contra hge; exact hnot (hU_τ.mpr ⟨hv_ls, Nat.le_of_not_lt hge⟩)
            have hv_in_sub : v ∈ sub := (hmem_sub v).mpr ⟨hv_ls, le_of_lt hv_lt_b⟩
            obtain ⟨iv, hiv_lt, hiv_eq⟩ := List.getElem_of_mem hv_in_sub
            have hvu : v = u := by
              rcases eq_or_lt_of_le huv with rfl | hlt_uv
              · rfl
              · exfalso
                have hgt_idx : 2 * h + 1 < iv := by
                  by_contra hle
                  rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with heq | hlt
                  · subst heq; omega
                  · have hlt' := List.pairwise_iff_getElem.mp hpw_sub iv (2 * h + 1) hiv_lt hidx_v2h1 hlt
                    change sub[iv]'hiv_lt < u at hlt'; omega
                have hiv_lt_k : iv < k := by
                  by_contra hge
                  rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
                  · rw [List.getElem?_eq_getElem hiv_lt] at hb_at_k
                    injection hb_at_k with h; omega
                  · omega
                omega
            exact ⟨s', hs'_Sp, b, hop_some, hb, hkeven,
              by rw [List.getElem?_eq_getElem hidx_v2h1]; exact congrArg some hvu.symm⟩
          · exfalso
            obtain ⟨hv_ls, hbv⟩ := hU_τ.mp hin
            apply hnot; unfold upperSpineSetV4; rw [hb1_u]
            exact ⟨(hge_b_iff hbv).mpr hv_ls, le_trans (le_of_lt hu_lt_b) hbv⟩
        · have hb1_b : proc.b1At (τ + 1) = some b := by
            rw [hb1_eq]
            change (if k = 2 * h + 2 then sub[2 * h + 1]? else some b) = some b
            simp only [hkeven, ↓reduceIte]
          have hiff : v ∈ upperSpineSetV4 proc (τ + 1) ↔ v ∈ upperSpineSetV4 proc τ := by
            unfold upperSpineSetV4; rw [hb1_b, show proc.b1At τ = some b from hb]
            exact ⟨fun ⟨h1, h2⟩ => ⟨(hge_b_iff h2).mp h1, h2⟩,
                   fun ⟨h1, h2⟩ => ⟨(hge_b_iff h2).mpr h1, h2⟩⟩
          exact ⟨fun h1 h2 => absurd (hiff.mp h2) h1, fun h1 h2 => absurd (hiff.mpr h1) h2⟩
  -- Induct on `τ₂` for both gain and loss
  have hgain : v ∉ upperSpineSetV4 proc τ₁ → v ∈ upperSpineSetV4 proc τ₂ →
      ∃ τ ∈ Finset.Ico τ₁ τ₂, ∃ s' ∈ Sp.toFinset, ∃ b : ℕ,
        proc.steps[τ]? = some (.pop s') ∧ proc.b1At τ = some b ∧
        let sub := takeThrough (leftSpine (proc.treeAt τ)) b
        let k := sub.length - 1
        let h := (k - 1) / 2
        k = 2 * h + 2 ∧ sub[2 * h + 1]? = some v := by
    induction hτ_le with
    | refl => intro h1 h2; exact absurd h2 h1
    | @step m hm ih =>
      intro h1 h2
      by_cases hvm : v ∈ upperSpineSetV4 proc m
      · obtain ⟨τ, hτ, rest⟩ := ih (by omega) h1 hvm
        exact ⟨τ, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hτ).1,
          lt_trans (Finset.mem_Ico.mp hτ).2 (Nat.lt_succ_self m)⟩, rest⟩
      · exact ⟨m, Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩,
          (one_step m (le_trans hτ₁_s hm) hτ₂_e).1 hvm h2⟩
  have hloss : v ∈ upperSpineSetV4 proc τ₁ → v ∉ upperSpineSetV4 proc τ₂ →
      ∃ τ ∈ Finset.Ico τ₁ τ₂,
        (proc.steps[τ]? = some .shift ∧ proc.b1At τ = some v) ∨
        (∃ u, proc.steps[τ]? = some (.upperRot u v)) := by
    clear hgain
    induction hτ_le with
    | refl => intro h1 h2; exact absurd h1 h2
    | @step m hm ih =>
      intro h1 h2
      by_cases hvm : v ∈ upperSpineSetV4 proc m
      · exact ⟨m, Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩,
          (one_step m (le_trans hτ₁_s hm) hτ₂_e).2 hvm h2⟩
      · obtain ⟨τ, hτ, rest⟩ := ih (by omega) h1 hvm
        exact ⟨τ, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hτ).1,
          lt_trans (Finset.mem_Ico.mp hτ).2 (Nat.lt_succ_self m)⟩, rest⟩
  exact ⟨hgain, hloss⟩

private theorem pin_witness_v4 {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T)
    {ℓ₁ ℓ₂ : Fin M} {X₁ X₂ : IntervalBlock} {p₁ p₂ c₁ c₂ u v : ℕ}
    (hX₁ : X₁ ∈ scaleTreePartitionChain T P M ℓ₁.castSucc)
    (hX₂ : X₂ ∈ scaleTreePartitionChain T P M ℓ₂.castSucc)
    (hp₁ : p₁ ∈ Finset.Icc 1 ((childSubblocks (scaleTreePartitionChain T P M ℓ₁.succ) X₁).length - 1))
    (hp₂ : p₂ ∈ Finset.Icc 1 ((childSubblocks (scaleTreePartitionChain T P M ℓ₂.succ) X₂).length - 1))
    (hc₁ : c₁ ∈ Finset.Icc (p₁ + 1) (childSubblocks (scaleTreePartitionChain T P M ℓ₁.succ) X₁).length)
    (hc₂ : c₂ ∈ Finset.Icc (p₂ + 1) (childSubblocks (scaleTreePartitionChain T P M ℓ₂.succ) X₂).length)
    (hu₁ : u ∈ (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ₁.succ) X₁) p₁).toFinset)
    (hu₂ : u ∈ (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ₂.succ) X₂) p₂).toFinset)
    (hv₁ : v ∈ (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ₁.succ) X₁) c₁).toFinset)
    (hv₂ : v ∈ (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ₂.succ) X₂) c₂).toFinset) :
    (ℓ₁, X₁, p₁, c₁) = (ℓ₂, X₂, p₂, c₂) := by
  have hChain := Solution.BucketB3PostEscape.Internal57.validScaleTree_chain hValid
  have hsep₁ := (Solution.BucketB3PostEscape.Internal56.subblock_pair_sepScale hChain ℓ₁ hX₁
    (Finset.mem_Icc.mp hp₁).1 (by have := (Finset.mem_Icc.mp hc₁).1; omega)
    (Finset.mem_Icc.mp hc₁).2 hu₁ hv₁).2.2.2.2.2.2.2
  have hsep₂ := (Solution.BucketB3PostEscape.Internal56.subblock_pair_sepScale hChain ℓ₂ hX₂
    (Finset.mem_Icc.mp hp₂).1 (by have := (Finset.mem_Icc.mp hc₂).1; omega)
    (Finset.mem_Icc.mp hc₂).2 hu₂ hv₂).2.2.2.2.2.2.2
  have hℓ_eq : ℓ₁ = ℓ₂ := Fin.ext (by omega)
  subst hℓ_eq
  obtain ⟨_, _, _, _, hsub₁, _, _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ₁ X₁ hX₁
  obtain ⟨_, _, _, _, hsub₂, _, _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ₁ X₂ hX₂
  have hp1_full : p₁ ∈ Finset.Icc 1 (childSubblocks (scaleTreePartitionChain T P M ℓ₁.succ) X₁).length :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp₁).1, le_trans (Finset.mem_Icc.mp hp₁).2 (Nat.sub_le _ _)⟩
  have hp2_full : p₂ ∈ Finset.Icc 1 (childSubblocks (scaleTreePartitionChain T P M ℓ₁.succ) X₂).length :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp₂).1, le_trans (Finset.mem_Icc.mp hp₂).2 (Nat.sub_le _ _)⟩
  have hX_eq : X₁ = X₂ :=
    ((hsub₁ p₁ hp1_full).2.2.2.2.2 u hu₁).2.2.symm.trans ((hsub₂ p₂ hp2_full).2.2.2.2.2 u hu₂).2.2
  subst hX_eq
  have hp_eq : p₁ = p₂ :=
    ((hsub₁ p₁ hp1_full).2.2.2.2.2 u hu₁).1.symm.trans ((hsub₁ p₂ hp2_full).2.2.2.2.2 u hu₂).1
  have hc1_full : c₁ ∈ Finset.Icc 1 (childSubblocks (scaleTreePartitionChain T P M ℓ₁.succ) X₁).length :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hc₁).1; omega, (Finset.mem_Icc.mp hc₁).2⟩
  have hc2_full : c₂ ∈ Finset.Icc 1 (childSubblocks (scaleTreePartitionChain T P M ℓ₁.succ) X₁).length :=
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hc₂).1; omega, (Finset.mem_Icc.mp hc₂).2⟩
  have hc_eq : c₁ = c₂ :=
    ((hsub₁ c₁ hc1_full).2.2.2.2.2 v hv₁).1.symm.trans ((hsub₁ c₂ hc2_full).2.2.2.2.2 v hv₂).1
  simp [hp_eq, hc_eq]

private theorem same_scale_intra_or_vXp_v4 {P r M : ℕ} {T : ScaleTree}
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P)
    (ℓ : Fin M) (X : IntervalBlock) (hX : X ∈ scaleTreePartitionChain T P M ℓ.castSucc)
    {p c₁ c₂ : ℕ}
    (hp : p ∈ Finset.Icc 1 ((childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length - 1))
    (hc₁ : c₁ ∈ Finset.Icc (p + 1) (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length)
    (hc₂ : c₂ ∈ Finset.Icc (c₁ + 1) (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X).length)
    {e : InternalPopRot} (he_rInt : e ∈ proc.rInt)
    (hes : e.s ∈ (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p).toFinset)
    (he_tau : e.stepIdx < tauEmpty proc (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p))
    (hex : e.x ∈ (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) c₁).toFinset)
    (hey : e.y ∈ (subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) c₂).toFinset) :
    let chain := scaleTreePartitionChain T P M
    let subs := childSubblocks (chain ℓ.succ) X
    (e.z ≤ (subblock1 subs c₂).hi → e ∈ b3Intra P proc chain) ∧
    ((subblock1 subs c₂).hi < e.z →
      e ∈ vXp P proc chain (ℓ.val + 1) X p ∧
      c₁ ∈ promotedSubblockIndices P proc chain (ℓ.val + 1) X p) := by
  dsimp only
  have hChain := Solution.BucketB3PostEscape.Internal57.validScaleTree_chain hValid
  have h1 := Solution.BucketB3PostEscape.Internal56.subblock_pair_sepScale hChain ℓ hX
    (Finset.mem_Icc.mp hp).1 (by have := (Finset.mem_Icc.mp hc₁).1; omega)
    (Finset.mem_Icc.mp hc₁).2 hes hex
  have h2 := Solution.BucketB3PostEscape.Internal56.subblock_pair_sepScale hChain ℓ hX
    (by have := (Finset.mem_Icc.mp hc₁).1; omega) (by have := (Finset.mem_Icc.mp hc₂).1; omega)
    (Finset.mem_Icc.mp hc₂).2 hex hey
  have hsep_sx : partSepScale P (scaleTreePartitionChain T P M) e.s e.x = ℓ.val + 1 :=
    h1.2.2.2.2.2.2.2
  have hsep_xy : partSepScale P (scaleTreePartitionChain T P M) e.x e.y = ℓ.val + 1 :=
    h2.2.2.2.2.2.2.2
  obtain ⟨_, _, _, _, hsub_c, _, _, _, _, _⟩ :=
    Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
  have hbp : blockAt (scaleTreePartitionChain T P M ℓ.succ) e.s =
      subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) p :=
    ((hsub_c p (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1,
      le_trans (Finset.mem_Icc.mp hp).2 (Nat.sub_le _ _)⟩)).2.2.2.2.2 e.s hes).2.1
  have hby : blockAt (scaleTreePartitionChain T P M ℓ.succ) e.y =
      subblock1 (childSubblocks (scaleTreePartitionChain T P M ℓ.succ) X) c₂ :=
    ((hsub_c c₂ (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hc₂).1; omega,
      (Finset.mem_Icc.mp hc₂).2⟩)).2.2.2.2.2 e.y hey).2.1
  have hℓ : 1 ≤ ℓ.val + 1 ∧ ℓ.val + 1 ≤ M := ⟨by omega, by omega⟩
  have hfin : (⟨ℓ.val + 1, Nat.lt_succ_of_le hℓ.2⟩ : Fin (M + 1)) = ℓ.succ := rfl
  refine ⟨fun hz_le => ?_, fun hz_gt => ?_⟩
  · unfold b3Intra; rw [Finset.mem_filter]
    refine ⟨he_rInt, ?_⟩
    simp only [hsep_xy, hℓ, and_self, ↓reduceDIte, hfin, hsep_sx, hby]
    exact ⟨trivial, hz_le⟩
  · have he_exit : e ∈ b3Exit P proc (scaleTreePartitionChain T P M) := by
      unfold b3Exit; rw [Finset.mem_filter]; refine ⟨he_rInt, ?_⟩
      simp only [hsep_xy, hℓ, and_self, ↓reduceDIte, hfin, hsep_sx, hby]
      exact ⟨trivial, hz_gt⟩
    have he_act : e ∈ b3ExitAct P proc (scaleTreePartitionChain T P M) := by
      unfold b3ExitAct; rw [Finset.mem_filter]; refine ⟨he_exit, ?_⟩
      simp only [hsep_xy, hℓ.2, ↓reduceDIte, hfin, hbp]; exact he_tau
    have he_vXp : e ∈ vXp P proc (scaleTreePartitionChain T P M) (ℓ.val + 1) X p := by
      unfold vXp; simp only [hℓ, and_self, ↓reduceDIte, hfin, Finset.mem_filter]
      exact ⟨he_act, hsep_xy, hes⟩
    refine ⟨he_vXp, ?_⟩
    unfold promotedSubblockIndices; simp only [hℓ, and_self, ↓reduceDIte, hfin, Finset.mem_filter]
    exact ⟨hc₁, e, he_vXp, hex⟩

private def witA1 {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : Fin M) (X : IntervalBlock) (p c : ℕ) : Prop :=
  let subs := childSubblocks (chain ℓ.succ) X
  ∃ τ < proc.steps.length, ∃ m₀ ∈ (subblock1 subs p).toFinset, ∃ u v : ℕ,
    (proc.treeAt τ).minKey? = some m₀ ∧
    proc.steps[τ]? = some (.upperRot u v) ∧
    v ∈ (subblock1 subs c).toFinset

private def witB1 {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : Fin M) (X : IntervalBlock) (p c : ℕ) : Prop :=
  let subs := childSubblocks (chain ℓ.succ) X
  ∃ e ∈ b3Intra P proc chain,
    e.s ∈ (subblock1 subs p).toFinset ∧ e.x ∈ (subblock1 subs c).toFinset

private def witB2 {M : ℕ} (P : ℕ) (T : ScaleTree) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : Fin M) (X : IntervalBlock) (p c : ℕ) : Prop :=
  let subs := childSubblocks (chain ℓ.succ) X
  ∃ e ∈ s1Set P T proc chain ∪ bLeafPre P proc chain,
    e.s ∈ (subblock1 subs p).toFinset ∧ e.y ∈ (subblock1 subs c).toFinset

private def witC1 {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : Fin M) (X : IntervalBlock) (p c : ℕ) : Prop :=
  let subs := childSubblocks (chain ℓ.succ) X
  ∃ s' ∈ Finset.Icc 1 P, ∃ b v : ℕ,
    s' ∈ (subblock1 subs p).toFinset ∧
    v ∈ (subblock1 subs c).toFinset ∧
    proc.b1At (proc.popStepIdx s') = some b ∧
    let sub := takeThrough (leftSpine (proc.treeAt (proc.popStepIdx s'))) b
    let k := sub.length - 1
    let h := (k - 1) / 2
    k = 2 * h + 2 ∧ sub[2 * h + 1]? = some v

private def witC2 {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : Fin M) (X : IntervalBlock) (p c : ℕ) : Prop :=
  let subs := childSubblocks (chain ℓ.succ) X
  ∃ τ < proc.steps.length, ∃ m₀ ∈ (subblock1 subs p).toFinset, ∃ v ∈ (subblock1 subs c).toFinset,
    (proc.treeAt τ).minKey? = some m₀ ∧
    ((proc.steps[τ]? = some .shift ∧ proc.b1At τ = some v) ∨
      (∃ u, proc.steps[τ]? = some (.upperRot u v)))

private noncomputable def gapWitnessSetV4 {M : ℕ} (P : ℕ) (T : ScaleTree)
    (proc : FoldedPopProcess P) (chain : Fin (M + 1) → List IntervalBlock)
    (ℓ : Fin M) (X : IntervalBlock) (p : ℕ) : Finset ℕ :=
  open Classical in
  let ℓ_val := ℓ.val + 1
  let subs := childSubblocks (chain ℓ.succ) X
  if X ∈ chain ℓ.castSucc ∧ p ∈ Finset.Icc 1 (subs.length - 1) then
    let G₀ := phaseSummaryBST P proc chain ℓ_val X p (proc.popStepIdx (subblock1 subs p).lo)
    let pi0 := leftSpine G₀
    let Fp := promotedSubblockIndices P proc chain ℓ_val X p
    (pi0.toFinset \ Fp).filter (fun c =>
      witA1 P proc chain ℓ X p c ∨
      witB1 P proc chain ℓ X p c ∨
      witB2 P T proc chain ℓ X p c ∨
      witC1 P proc chain ℓ X p c ∨
      witC2 P proc chain ℓ X p c)
  else ∅

private theorem card_le_of_injOn_v4 {α β : Type*}
    {s : Finset α} {t : Finset β} (f : α → β)
    (hmaps : ∀ x ∈ s, f x ∈ t)
    (hinj : ∀ x₁ ∈ s, ∀ x₂ ∈ s, f x₁ = f x₂ → x₁ = x₂) :
    s.card ≤ t.card := by
  classical
  rw [← Finset.card_image_of_injOn (fun x₁ hx₁ x₂ hx₂ h => hinj x₁ hx₁ x₂ hx₂ h)]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)

private theorem card_range_filter_list_v4 {α : Type*} (xs : List α) (f : α → Bool) :
    ((Finset.range xs.length).filter (fun i => (xs[i]?.elim false f) = true)).card =
      (xs.filter f).length := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton rest a ih =>
    simp only [List.length_append, List.length_singleton, List.filter_append, List.filter_cons,
      List.filter_nil]
    rw [Finset.range_add_one, Finset.filter_insert]
    have hcongr : (Finset.range rest.length).filter
        (fun i => ((rest ++ [a])[i]?.elim false f) = true) =
        (Finset.range rest.length).filter (fun i => (rest[i]?.elim false f) = true) :=
      Finset.filter_congr fun i hi => by rw [List.getElem?_append_left (Finset.mem_range.mp hi)]
    rw [hcongr]
    have hlast : (rest ++ [a])[rest.length]? = some a := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have hnot : rest.length ∉
        (Finset.range rest.length).filter (fun i => (rest[i]?.elim false f) = true) :=
      fun hm => lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    rw [hlast]
    cases hfa : f a
    · simp [hfa, ih]
    · simp only [Option.elim_some, hfa, ↓reduceIte, List.length_singleton]
      rw [← Finset.singleton_union,
          Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hnot),
          Finset.card_singleton, ih]
      omega

private theorem kL_props_v4 {P : ℕ} (hP : 1 ≤ P) (proc : FoldedPopProcess P) :
    proc.kRot ≤ proc.kL ∧ proc.kL < 2 * P ∧
    proc.kL = (proc.steps.filter (fun | .shift => true | .upperRot _ _ => true | _ => false)).length := by
  have hsum : ∀ xs : List FoldedOp,
      (xs.filter (fun | .shift => true | _ => false)).length +
      (xs.filter (fun | .upperRot _ _ => true | _ => false)).length =
      (xs.filter (fun | .shift => true | .upperRot _ _ => true | _ => false)).length := by
    intro xs; induction xs with
    | nil => rfl
    | cons op r ih => cases op <;> simp <;> omega
  have heq : proc.kL = (proc.steps.filter
      (fun | .shift => true | .upperRot _ _ => true | _ => false)).length := hsum proc.steps
  have hkrot : proc.kRot ≤ proc.kL := by unfold FoldedPopProcess.kL; omega
  rcases proc.hKLBound with ⟨rfl, _⟩ | ⟨_, hlt⟩
  · omega
  · exact ⟨hkrot, heq ▸ hlt, heq⟩

/-- **Lemma 5.12** (`lem:b3-gaps`, `main_v4.tex`):
1. Unguarded per-lead-block right-reach `R_{G_0}(c_{t+1}) ≤ R_{G_end}(c_t)` for every lead
   block `c_t ∈ ℱ_p` on `Π_0` (plus the maximal contiguous run property);
2. All-gaps witness sets `U_witness ℓ X p ⊆ Π_0 \ ℱ_p` (no `scaleI < g` restriction) with
   `g - 3 ≤ |U_witness ∩ gap|` and `totalU ≤ |b3Intra| + |s1Set| + |bLeafPre| + 2 kL + P < 15 P`
   (eliminating `isWitA2` since Case A evictions cannot be pop rotations). -/
theorem lem_5_12_b3_gaps_v4 (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    (∀ (ℓ : Fin M) (X : IntervalBlock), X ∈ chain ℓ.castSucc →
      let ℓ_val := ℓ.val + 1
      let subs := childSubblocks (chain ℓ.succ) X
      ∀ p ∈ Finset.Icc 1 (subs.length - 1),
        let G₀ := phaseSummaryBST P proc chain ℓ_val X p (proc.popStepIdx (subblock1 subs p).lo)
        let G_end := phaseSummaryBST P proc chain ℓ_val X p (tauEmpty proc (subblock1 subs p))
        let pi0 := leftSpine G₀
        let Fp := promotedSubblockIndices P proc chain ℓ_val X p
        1 ≤ pi0.length ∧
        (∀ c ∈ Fp, c ∈ pi0.dropLast) ∧
        (∀ t : ℕ, t + 1 < pi0.length → (pi0[t]?).getD 0 ∈ Fp →
          rightReach G₀ ((pi0[t + 1]?).getD 0) ≤ rightReach G_end ((pi0[t]?).getD 0)) ∧
        (∀ a b : ℕ, a ≤ b → b + 1 < pi0.length →
          (∀ t : ℕ, a ≤ t → t ≤ b → (pi0[t]?).getD 0 ∈ Fp) →
          (a = 0 ∨ (pi0[a - 1]?).getD 0 ∉ Fp) →
          (pi0[b + 1]?).getD 0 ∉ Fp →
          (∀ t : ℕ, a ≤ t → t < b →
            leadPopKey P proc chain ℓ_val X p ((pi0[t + 1]?).getD 0) <
              leadPopKey P proc chain ℓ_val X p ((pi0[t]?).getD 0)) ∧
          (∀ t : ℕ, a ≤ t → t ≤ b →
            rightReach G₀ ((pi0[b + 1]?).getD 0) ≤ rightReach G_end ((pi0[t]?).getD 0)))) ∧
    (∃ U_witness : Fin M → IntervalBlock → ℕ → Finset ℕ,
      (∀ (ℓ : Fin M) (X : IntervalBlock), X ∈ chain ℓ.castSucc →
        let ℓ_val := ℓ.val + 1
        let subs := childSubblocks (chain ℓ.succ) X
        ∀ p ∈ Finset.Icc 1 (subs.length - 1),
          let G₀ := phaseSummaryBST P proc chain ℓ_val X p (proc.popStepIdx (subblock1 subs p).lo)
          let pi0 := leftSpine G₀
          let Fp := promotedSubblockIndices P proc chain ℓ_val X p
          U_witness ℓ X p ⊆ pi0.toFinset \ Fp ∧
          ∀ a b : ℕ, a < b → b < pi0.length →
            (pi0[a]?).getD 0 ∈ Fp → (pi0[b]?).getD 0 ∈ Fp →
            (∀ t : ℕ, a < t → t < b → (pi0[t]?).getD 0 ∉ Fp) →
            let g := b - a - 1
            let gapSet := (Finset.Ioo a b).image (fun t => (pi0[t]?).getD 0)
            g - 3 ≤ (U_witness ℓ X p ∩ gapSet).card) ∧
      (let totalU := ∑ ℓ : Fin M,
         ((chain ℓ.castSucc).map (fun X =>
           let subs := childSubblocks (chain ℓ.succ) X
           ∑ p ∈ Finset.Icc 1 (subs.length - 1), (U_witness ℓ X p).card)).sum
       totalU ≤ (b3Intra P proc chain).card + (s1Set P T proc chain).card +
                  (bLeafPre P proc chain).card + 2 * proc.kL + P ∧
       totalU < 15 * P)) := by
  classical
  dsimp only
  set chain := scaleTreePartitionChain T P M
  have hP : 1 ≤ P := hValid.1
  have hM : 1 ≤ M := hValid.2.1.2.1
  have hChain := Solution.BucketB3PostEscape.Internal57.validScaleTree_chain hValid
  have hpart1_base := (w_lem_5_12_base P r M T hValid proc).1
  refine ⟨?_, gapWitnessSetV4 P T proc chain, ?_, ?_⟩
  · -- Part (1): deduce unguarded `t` bound from maximal contiguous run bound
    intro ℓ X hX p hp
    obtain ⟨hlen1, hdrop, hrun⟩ := hpart1_base ℓ X hX p hp
    refine ⟨hlen1, hdrop, ?_, hrun⟩
    intro t ht1 ht_Fp
    set subs := childSubblocks (chain ℓ.succ) X
    set G₀ := phaseSummaryBST P proc chain (ℓ.val + 1) X p (proc.popStepIdx (subblock1 subs p).lo)
    set pi0 := leftSpine G₀
    set Fp := promotedSubblockIndices P proc chain (ℓ.val + 1) X p
    have hG0_bst : G₀.IsBST := by
      obtain ⟨_, hph, _⟩ := w_lem_5_11 P r M T hValid proc ℓ X hX
      obtain ⟨hs, he, hbk, _, _⟩ := hph p hp
      exact (hbk _ (Finset.mem_Icc.mpr ⟨le_rfl, le_trans hs he⟩)).1
    have hpw := Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt hG0_bst
    have hlast_not : (pi0[pi0.length - 1]?).getD 0 ∉ Fp := by
      intro hin
      have hd := hdrop _ hin
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hd
      have hi_len : i < pi0.length - 1 := by simpa [List.length_dropLast] using hi_lt
      have hget_dl : pi0.dropLast[i]'hi_lt = pi0[i]'(by omega) := List.getElem_dropLast hi_lt
      rw [hget_dl, List.getElem?_eq_getElem (by omega)] at hi_eq
      have hlt := List.pairwise_iff_getElem.mp hpw i (pi0.length - 1)
        (lt_trans hi_len (Nat.sub_lt (by omega) Nat.zero_lt_one))
        (Nat.sub_lt (by omega) Nat.zero_lt_one) hi_len
      simp only [Option.getD_some] at hi_eq
      change pi0[i]'(by omega) < pi0[pi0.length - 1]'(by omega) at hlt; omega
    -- Left endpoint `a ≤ t`
    have hex_a : ∃ a ≤ t, (∀ k, a ≤ k → k ≤ t → (pi0[k]?).getD 0 ∈ Fp) ∧
        (a = 0 ∨ (pi0[a - 1]?).getD 0 ∉ Fp) := by
      let S := (Finset.range (t + 1)).filter (fun a => ∀ k, a ≤ k → k ≤ t → (pi0[k]?).getD 0 ∈ Fp)
      have hne : S.Nonempty := ⟨t, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self t), fun k h1 h2 => by
          have hkt : k = t := by omega
          subst hkt; exact ht_Fp⟩⟩
      let a := S.min' hne
      have ha_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
      refine ⟨a, by have := Finset.mem_range.mp ha_mem.1; omega, ha_mem.2, ?_⟩
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · right; intro hin
        have hlt_min : a - 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ha_mem.1; omega),
           fun k h1 h2 => by
             rcases eq_or_lt_of_le h1 with rfl | hgt
             · exact hin
             · exact ha_mem.2 k (by omega) h2⟩
        have := Finset.min'_le S (a - 1) hlt_min; omega
    -- Right endpoint `b ≥ t`
    have hex_b : ∃ b, t ≤ b ∧ b + 1 < pi0.length ∧
        (∀ k, t ≤ k → k ≤ b → (pi0[k]?).getD 0 ∈ Fp) ∧ (pi0[b + 1]?).getD 0 ∉ Fp := by
      let S := (Finset.Ioc t (pi0.length - 1)).filter (fun k => (pi0[k]?).getD 0 ∉ Fp)
      have hne : S.Nonempty := ⟨pi0.length - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩, hlast_not⟩⟩
      let m := S.min' hne
      have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
      have hm_Ioc := Finset.mem_Ioc.mp hm_mem.1
      have hmsub : m - 1 + 1 = m := by omega
      refine ⟨m - 1, by omega, by omega, fun k h1 h2 => ?_, by rw [hmsub]; exact hm_mem.2⟩
      by_contra hnot
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact hnot ht_Fp
      · have hkS : k ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hgt, by omega⟩, hnot⟩
        have := Finset.min'_le S k hkS; omega
    obtain ⟨a, hat, ha_all, ha_edge⟩ := hex_a
    obtain ⟨b, htb, hb1_lt, hb_all, hb_not⟩ := hex_b
    have hab_all : ∀ k, a ≤ k → k ≤ b → (pi0[k]?).getD 0 ∈ Fp := fun k h1 h2 => by
      by_cases hkt : k ≤ t
      · exact ha_all k h1 hkt
      · exact hb_all k (by omega) h2
    have hreach := (hrun a b (le_trans hat htb) hb1_lt hab_all ha_edge hb_not).2 t hat htb
    have hle_R : rightReach G₀ ((pi0[t + 1]?).getD 0) ≤ rightReach G₀ ((pi0[b + 1]?).getD 0) := by
      rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem hb1_lt]
      simp only [Option.getD_some]
      apply rightReach_leftSpine_mono hG0_bst (List.getElem_mem ht1) (List.getElem_mem hb1_lt)
      rcases eq_or_lt_of_le (show t + 1 ≤ b + 1 by omega) with heq | hlt
      · simp [heq]
      · exact le_of_lt (List.pairwise_iff_getElem.mp hpw _ _ ht1 hb1_lt hlt)
    exact le_trans hle_R hreach
  · -- Part (2a): local gap-witness coverage for ALL gaps (no `scaleI < g`, no `isWitA2`)
    intro ℓ X hX p hp
    have hU_eq : gapWitnessSetV4 P T proc chain ℓ X p =
        (let ℓ_val := ℓ.val + 1
         let subs := childSubblocks (chain ℓ.succ) X
         let G₀ := phaseSummaryBST P proc chain ℓ_val X p (proc.popStepIdx (subblock1 subs p).lo)
         let pi0 := leftSpine G₀
         let Fp := promotedSubblockIndices P proc chain ℓ_val X p
         (pi0.toFinset \ Fp).filter (fun c =>
           witA1 P proc chain ℓ X p c ∨
           witB1 P proc chain ℓ X p c ∨
           witB2 P T proc chain ℓ X p c ∨
           witC1 P proc chain ℓ X p c ∨
           witC2 P proc chain ℓ X p c)) := by
      unfold gapWitnessSetV4; simp only [hX, hp, and_self, ↓reduceIte]
    refine ⟨by rw [hU_eq]; exact Finset.filter_subset _ _, ?_⟩
    intro a b hab hb_lt ha_Fp hb_Fp hno_Fp
    obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
    obtain ⟨hX1, _, hXP, _, hsub_c, hsub_lt, _, _, _, hsub_cover⟩ :=
      Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
    obtain ⟨_, hsmax_Sphi, _, htEmpty_len, haw⟩ := active_window_basic hValid proc ℓ X hX hp
    obtain ⟨_, h57_phase, _⟩ := w_lem_5_11 P r M T hValid proc ℓ X hX
    obtain ⟨htStart_tau, htau_tEnd, hG_bst_keys, _, _⟩ := h57_phase p hp
    have hFp_drop := (hpart1_base ℓ X hX p hp).2.1
    have h36_rot := (w_lem_3_8 P hP proc).2.1.2
    obtain ⟨_, hpop_props, hpop_mono, _, _⟩ :=
      Solution.BucketB3PostEscape.Internal57.popStepIdx_and_insStep_props proc
    obtain ⟨hbst_all, _⟩ := Solution.BucketB3PostEscape.Internal57.proc_tree_bst_and_step_keys proc
    set ℓ_val := ℓ.val + 1
    set subs := childSubblocks (chain ℓ.succ) X
    set K_X := subs.length
    set tStart := proc.popStepIdx (subblock1 subs p).lo
    set tEmpty := tauEmpty proc (subblock1 subs p)
    set G₀ := phaseSummaryBST P proc chain ℓ_val X p tStart
    set pi0 := leftSpine G₀
    set Fp := promotedSubblockIndices P proc chain ℓ_val X p
    set gapSet := (Finset.Ioo a b).image (fun t => (pi0[t]?).getD 0)
    have hG0_bk := hG_bst_keys tStart (Finset.mem_Icc.mpr ⟨le_rfl, le_trans htStart_tau htau_tEnd⟩)
    have hpi0_pw := Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt hG0_bk.1
    have get_pi0 : ∀ {i : ℕ} (h : i < pi0.length), (pi0[i]?).getD 0 = pi0[i]'h := by
      intro i h; simp [List.getElem?_eq_getElem h]
    have pi0_lt_iff : ∀ {i₁ i₂ : ℕ} (h1 : i₁ < pi0.length) (h2 : i₂ < pi0.length),
        pi0[i₁]'h1 < pi0[i₂]'h2 ↔ i₁ < i₂ := fun h1 h2 =>
      ⟨fun hlt => by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (List.pairwise_iff_getElem.mp hpi0_pw _ _ h2 h1 hgt),
       List.pairwise_iff_getElem.mp hpi0_pw _ _ h1 h2⟩
    have ha_lt : a < pi0.length := lt_trans hab hb_lt
    set c_a := (pi0[a]?).getD 0
    set c_b := (pi0[b]?).getD 0
    have hca_eq : c_a = pi0[a]'ha_lt := get_pi0 ha_lt
    have hcb_eq : c_b = pi0[b]'hb_lt := get_pi0 hb_lt
    have hFp_lt_cb : ∀ d ∈ Fp, d < c_b → d ≤ c_a := by
      intro d hd_Fp hd_lt
      have hd_pi0 : d ∈ pi0 := List.dropLast_subset pi0 (hFp_drop d hd_Fp)
      obtain ⟨td, htd_lt, rfl⟩ := List.getElem_of_mem hd_pi0
      rw [hcb_eq, pi0_lt_iff htd_lt hb_lt] at hd_lt
      by_contra hgt_a
      have hgt' : c_a < pi0[td]'htd_lt := Nat.lt_of_not_le hgt_a
      rw [hca_eq, pi0_lt_iff ha_lt htd_lt] at hgt'
      exact hno_Fp td hgt' hd_lt (by rw [get_pi0 htd_lt]; exact hd_Fp)
    have hgap_card : gapSet.card = b - a - 1 := by
      have hinj : Set.InjOn (fun t => (pi0[t]?).getD 0) (Finset.Ioo a b : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁ < pi0.length := lt_trans (Finset.mem_Ioo.mp ht₁).2 hb_lt
        have h2 : t₂ < pi0.length := lt_trans (Finset.mem_Ioo.mp ht₂).2 hb_lt
        dsimp only at heq; rw [get_pi0 h1, get_pi0 h2] at heq
        rcases lt_trichotomy t₁ t₂ with h | rfl | h
        · exact absurd ((pi0_lt_iff h1 h2).mpr h) (by rw [heq]; exact lt_irrefl _)
        · rfl
        · exact absurd ((pi0_lt_iff h2 h1).mpr h) (by rw [heq]; exact lt_irrefl _)
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ioo]
    have hgap_props : ∀ c ∈ gapSet,
        c ∈ pi0 ∧ c ∉ Fp ∧ c ∈ Finset.Icc (p + 1) K_X ∧ c_a < c ∧ c < c_b := by
      intro c hc
      obtain ⟨t, ht_Ioo, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hat, htb⟩ := Finset.mem_Ioo.mp ht_Ioo
      have ht_lt : t < pi0.length := lt_trans htb hb_lt
      have hct := get_pi0 ht_lt
      have hc_pi0 : (pi0[t]?).getD 0 ∈ pi0 := hct ▸ List.getElem_mem ht_lt
      have hc_kf : (pi0[t]?).getD 0 ∈ Finset.Icc (p + 1) K_X :=
        hG0_bk.2 ▸ (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset G₀ _).mp
          (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hc_pi0)
      exact ⟨hc_pi0, hno_Fp t hat htb, hc_kf,
        by rw [hca_eq, hct, pi0_lt_iff ha_lt ht_lt]; exact hat,
        by rw [hct, hcb_eq, pi0_lt_iff ht_lt hb_lt]; exact htb⟩
    obtain ⟨hidag_start, hidag_empty,
      ⟨e_a, _, _, hea_rInt, hea_x, _, hea_step, hra_eq, hca_ls_idag, hea_min⟩, hcorr_a⟩ :=
      spine_correspondence_v4 hValid proc ℓ X hX hp ha_Fp
    set idag := proc.popStepIdx (leadPopKey P proc chain ℓ_val X p c_a)
    set Bp_idag := phaseBlockBST P proc chain ℓ_val X p idag
    set G_idag := phaseSummaryBST P proc chain ℓ_val X p idag
    set rc : ℕ → ℕ := fun c =>
      (Solution.BucketB3PostEscape.Internal57.firstInBlock? Bp_idag (subblock1 subs c)).getD 0
    obtain ⟨histar_start, histar_empty,
      ⟨e_b, _, _, heb_rInt, heb_x, _, heb_step, _, _, _⟩, _⟩ :=
      spine_correspondence_v4 hValid proc ℓ X hX hp hb_Fp
    set istar := proc.popStepIdx (leadPopKey P proc chain ℓ_val X p c_b)
    obtain ⟨hτ_idag_raw, b1_idag, hop_idag_raw, hb1_idag_raw, hh_idag_raw, _, _, hxa_sub_raw, _, _⟩ :=
      (Solution.BucketB3PostEscape.Internal57.mem_rInt_iff proc e_a).mp hea_rInt
    have hidag_lt_len : idag < proc.steps.length := hea_step ▸ hτ_idag_raw
    have hop_idag : proc.steps[idag]? = some (.pop e_a.s) := by
      rw [← hea_step, List.getElem?_eq_getElem hτ_idag_raw, hop_idag_raw]
    have heas_Sp : e_a.s ∈ (subblock1 subs p).toFinset :=
      (haw idag hidag_start hidag_empty).2.2.2.2 e_a.s hop_idag
    have hb1_idag : proc.b1At idag = some b1_idag := hea_step ▸ hb1_idag_raw
    have hb1_idag_ls : b1_idag ∈ leftSpine (proc.treeAt idag) := by
      have hv := (Solution.BucketB3PostEscape.Internal57.proc_step_at proc hτ_idag_raw).1
      rw [hop_idag_raw] at hv
      rcases hv with ⟨bt, _, _, hbt, hbls⟩
      change proc.b1At e_a.stepIdx = some bt at hbt
      rw [hea_step] at hbt hbls; rw [hb1_idag] at hbt; injection hbt with h; exact h ▸ hbls
    set sub_idag := takeThrough (leftSpine (proc.treeAt idag)) b1_idag
    set k_idag := sub_idag.length - 1
    set h_idag := (k_idag - 1) / 2
    have hxa_sub : sub_idag[2 * e_a.j - 1]? = some e_a.x := by
      dsimp [sub_idag]; rw [← hea_step]; exact hxa_sub_raw
    have hpw_ls_idag := Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt
      (hbst_all idag (le_of_lt hidag_lt_len)).1
    obtain ⟨_, hsub_idag_ne, hpw_sub_idag, _, hsub_idag_last, hmem_sub_idag⟩ :=
      Solution.BucketB3PostEscape.Internal57.takeThrough_props hpw_ls_idag hb1_idag_ls
    obtain ⟨hτ_istar_raw, b1_istar, hop_istar_raw, hb1_istar_raw, _, _, _, _, hyb_sub_raw, _⟩ :=
      (Solution.BucketB3PostEscape.Internal57.mem_rInt_iff proc e_b).mp heb_rInt
    have hb1_istar : proc.b1At istar = some b1_istar := heb_step ▸ hb1_istar_raw
    have hb1_istar_ls : b1_istar ∈ leftSpine (proc.treeAt istar) := by
      have hv := (Solution.BucketB3PostEscape.Internal57.proc_step_at proc hτ_istar_raw).1
      rw [hop_istar_raw] at hv
      rcases hv with ⟨bt, _, _, hbt, hbls⟩
      change proc.b1At e_b.stepIdx = some bt at hbt
      rw [heb_step] at hbt hbls; rw [hb1_istar] at hbt; injection hbt with h; exact h ▸ hbls
    rw [heb_step] at hyb_sub_raw
    have hpw_ls_istar := Solution.BucketB3PostEscape.Internal57.leftSpine_pairwise_lt
      (hbst_all istar (le_of_lt (heb_step ▸ hτ_istar_raw))).1
    obtain ⟨_, _, _, _, _, hmem_sub_istar⟩ :=
      Solution.BucketB3PostEscape.Internal57.takeThrough_props hpw_ls_istar hb1_istar_ls
    have heb_x_lt_b1 : e_b.x < b1_istar := by
      have hyb_le := ((hmem_sub_istar e_b.y).mp (List.mem_of_getElem? hyb_sub_raw)).2
      have := (h36_rot e_b heb_rInt).2.2.1; omega
    have hca_pK : c_a ∈ Finset.Icc (p + 1) K_X :=
      hG0_bk.2 ▸ (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset G₀ _).mp
        (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine (hca_eq ▸ List.getElem_mem ha_lt))
    have hcb_pK : c_b ∈ Finset.Icc (p + 1) K_X :=
      hG0_bk.2 ▸ (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset G₀ _).mp
        (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine (hcb_eq ▸ List.getElem_mem hb_lt))
    have rc_props_gap : ∀ {c : ℕ}, c ∈ gapSet →
        rc c ∈ (subblock1 subs c).toFinset ∧ subblockIndex1 subs (rc c) = c := fun hc => by
      obtain ⟨_, _, hc_pK, hca_c, _⟩ := hgap_props _ hc
      have h := hcorr_a _ (Finset.mem_Icc.mpr ⟨le_of_lt hca_c, (Finset.mem_Icc.mp hc_pK).2⟩)
      exact ⟨h.1, h.2.1⟩
    let excl1 := gapSet.filter (fun c => k_idag = 2 * h_idag + 2 ∧
      sub_idag[2 * h_idag + 1]? = some (rc c))
    let excl2 := gapSet.filter (fun c => ∃ j : ℕ, (1 ≤ j ∧ j ≤ h_idag) ∧
      sub_idag[2 * j - 1]? = some (rc c) ∧ ∃ y, sub_idag[2 * j]? = some y ∧ X.hi < y)
    let excl3 := gapSet.filter (fun c => ∃ j : ℕ, (1 ≤ j ∧ j ≤ h_idag) ∧
      sub_idag[2 * j]? = some (rc c) ∧ ∃ x, sub_idag[2 * j - 1]? = some x ∧ x ≤ e_a.x)
    have hexcl1_card : excl1.card ≤ 1 := Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => by
      obtain ⟨h1g, _, h1⟩ := Finset.mem_filter.mp hc₁
      obtain ⟨h2g, _, h2⟩ := Finset.mem_filter.mp hc₂
      rw [h1] at h2; injection h2 with heq
      rw [← (rc_props_gap h1g).2, ← (rc_props_gap h2g).2, heq]
    have hexcl2_lt : ∀ {c₁ c₂}, c₁ ∈ excl2 → c₂ ∈ excl2 → c₁ < c₂ → False := by
      intro c₁ c₂ hc₁ hc₂ hlt12
      obtain ⟨h1g, j₁, _, hj₁x, y₁, hj₁y, hy₁⟩ := Finset.mem_filter.mp hc₁
      obtain ⟨h2g, j₂, _, hj₂x, _, _, _⟩ := Finset.mem_filter.mp hc₂
      have hc1_pK := (hgap_props c₁ h1g).2.2.1
      have hc2_pK := (hgap_props c₂ h2g).2.2.1
      have hrc_lt : rc c₁ < rc c₂ :=
        lt_of_le_of_lt (Finset.mem_Icc.mp (rc_props_gap h1g).1).2
          (lt_of_lt_of_le (hsub_lt c₁ c₂ (by have := (Finset.mem_Icc.mp hc1_pK).1; omega) hlt12
            (Finset.mem_Icc.mp hc2_pK).2) (Finset.mem_Icc.mp (rc_props_gap h2g).1).1)
      have hrc2_X : rc c₂ ≤ X.hi := le_trans (Finset.mem_Icc.mp (rc_props_gap h2g).1).2
        (hsub_c c₂ (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hc2_pK).1; omega,
          (Finset.mem_Icc.mp hc2_pK).2⟩)).2.2.2.2.1
      obtain ⟨h1xl, h1xe⟩ := List.getElem?_eq_some_iff.mp hj₁x
      obtain ⟨h1yl, h1ye⟩ := List.getElem?_eq_some_iff.mp hj₁y
      obtain ⟨h2xl, h2xe⟩ := List.getElem?_eq_some_iff.mp hj₂x
      have hj_lt : 2 * j₁ - 1 < 2 * j₂ - 1 := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · have : rc c₁ = rc c₂ := by rw [← h1xe, ← h2xe]; simp [heq]
          omega
        · have := List.pairwise_iff_getElem.mp hpw_sub_idag _ _ h2xl h1xl hgt
          rw [h2xe, h1xe] at this; omega
      have := List.pairwise_iff_getElem.mp hpw_sub_idag (2 * j₁) (2 * j₂ - 1) h1yl h2xl (by omega)
      rw [h1ye, h2xe] at this; omega
    have hexcl2_card : excl2.card ≤ 1 := Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · exact hexcl2_lt hc₁ hc₂ h
      · exact hexcl2_lt hc₂ hc₁ h
    have hexcl3_lt : ∀ {c₁ c₂}, c₁ ∈ excl3 → c₂ ∈ excl3 → c₁ < c₂ → False := by
      intro c₁ c₂ hc₁ hc₂ hlt12
      obtain ⟨h1g, j₁, _, hj₁y, _, _, _⟩ := Finset.mem_filter.mp hc₁
      obtain ⟨h2g, j₂, ⟨hj2p, _⟩, hj₂y, x₂, hj₂x, hx₂⟩ := Finset.mem_filter.mp hc₂
      obtain ⟨_, _, hc1_pK, hca_c1, _⟩ := hgap_props c₁ h1g
      have hc2_pK := (hgap_props c₂ h2g).2.2.1
      have hxa_rc1 : e_a.x < rc c₁ :=
        lt_of_le_of_lt (Finset.mem_Icc.mp hea_x).2
          (lt_of_lt_of_le (hsub_lt c_a c₁ (by have := (Finset.mem_Icc.mp hca_pK).1; omega) hca_c1
            (Finset.mem_Icc.mp hc1_pK).2) (Finset.mem_Icc.mp (rc_props_gap h1g).1).1)
      have hrc_lt : rc c₁ < rc c₂ :=
        lt_of_le_of_lt (Finset.mem_Icc.mp (rc_props_gap h1g).1).2
          (lt_of_lt_of_le (hsub_lt c₁ c₂ (by have := (Finset.mem_Icc.mp hc1_pK).1; omega) hlt12
            (Finset.mem_Icc.mp hc2_pK).2) (Finset.mem_Icc.mp (rc_props_gap h2g).1).1)
      obtain ⟨h1yl, h1ye⟩ := List.getElem?_eq_some_iff.mp hj₁y
      obtain ⟨h2yl, h2ye⟩ := List.getElem?_eq_some_iff.mp hj₂y
      obtain ⟨h2xl, h2xe⟩ := List.getElem?_eq_some_iff.mp hj₂x
      have hj_lt : 2 * j₁ < 2 * j₂ := by
        by_contra hge
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
        · have : rc c₁ = rc c₂ := by rw [← h1ye, ← h2ye]; simp [heq]
          omega
        · have := List.pairwise_iff_getElem.mp hpw_sub_idag _ _ h2yl h1yl hgt
          rw [h2ye, h1ye] at this; omega
      have hle_x2 : rc c₁ ≤ x₂ := by
        rcases eq_or_lt_of_le (show 2 * j₁ ≤ 2 * j₂ - 1 by omega) with heq | hlt
        · rw [← h1ye, ← h2xe]; simp [heq]
        · exact le_of_lt (by
            have := List.pairwise_iff_getElem.mp hpw_sub_idag _ _ h1yl h2xl hlt
            rwa [h1ye, h2xe] at this)
      omega
    have hexcl3_card : excl3.card ≤ 1 := Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · exact hexcl3_lt hc₁ hc₂ h
      · exact hexcl3_lt hc₂ hc₁ h
    have hcover : gapSet ⊆
        (gapWitnessSetV4 P T proc chain ℓ X p ∩ gapSet) ∪ (excl1 ∪ excl2 ∪ excl3) := by
      intro c hc_gap
      by_cases hc_ex : c ∈ excl1 ∪ excl2 ∪ excl3
      · exact Finset.mem_union_right _ hc_ex
      refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨?_, hc_gap⟩)
      simp only [Finset.mem_union, not_or] at hc_ex
      rcases hc_ex with ⟨⟨hc_ne1, hc_ne2⟩, hc_ne3⟩
      obtain ⟨hc_pi0, hc_not_Fp, hc_pK, hca_lt_c, hc_lt_cb⟩ := hgap_props c hc_gap
      have hc_1K : c ∈ Finset.Icc 1 K_X :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hc_pK).1; omega, (Finset.mem_Icc.mp hc_pK).2⟩
      obtain ⟨hrc_Fin, _, hls_G_iff, hls_gt_hi⟩ :=
        hcorr_a c (Finset.mem_Icc.mpr ⟨le_of_lt hca_lt_c, (Finset.mem_Icc.mp hc_pK).2⟩)
      rw [hU_eq, Finset.mem_filter]
      refine ⟨Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hc_pi0, hc_not_Fp⟩, ?_⟩
      by_cases hc_Gidag : c ∈ leftSpine G_idag
      · have hrc_ls : rc c ∈ leftSpine (proc.treeAt idag) := hls_G_iff.mp hc_Gidag
        by_cases hrc_lt_b1 : rc c < b1_idag
        · -- Case B
          obtain ⟨iq, hiq_lt, hiq_eq⟩ := List.getElem_of_mem
            ((hmem_sub_idag (rc c)).mpr ⟨hrc_ls, le_of_lt hrc_lt_b1⟩)
          have hsub_pos : 0 < sub_idag.length := by
            change sub_idag ≠ [] at hsub_idag_ne
            exact List.length_pos_of_ne_nil hsub_idag_ne
          have hk_lt_len : k_idag < sub_idag.length := by dsimp only [k_idag]; omega
          have hb1_k : sub_idag[k_idag]'hk_lt_len = b1_idag := by
            have := @List.getLast?_eq_getElem? _ sub_idag
            change sub_idag.getLast? = some b1_idag at hsub_idag_last
            rw [hsub_idag_last, List.getElem?_eq_getElem (show sub_idag.length - 1 < sub_idag.length by omega)] at this
            injection this with h
            exact h.symm
          have hiq_lt_k : iq < k_idag := by
            by_contra hge
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
            · rw [← hiq_eq, hb1_k] at hrc_lt_b1; exact lt_irrefl _ hrc_lt_b1
            · dsimp only [k_idag, sub_idag] at hgt; omega
          have hxa_lt_rc : e_a.x < rc c :=
            lt_of_le_of_lt (Finset.mem_Icc.mp hea_x).2
              (lt_of_lt_of_le (hsub_lt c_a c (by have := (Finset.mem_Icc.mp hca_pK).1; omega)
                hca_lt_c (Finset.mem_Icc.mp hc_pK).2) (Finset.mem_Icc.mp hrc_Fin).1)
          obtain ⟨hxa_il, hxa_ie⟩ := List.getElem?_eq_some_iff.mp hxa_sub
          have hxa_lt_iq : 2 * e_a.j - 1 < iq := by
            by_contra hge
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
            · have : rc c = e_a.x := by rw [← hiq_eq, ← hxa_ie]; congr 1
              omega
            · have := List.pairwise_iff_getElem.mp hpw_sub_idag _ _ hiq_lt hxa_il hgt
              rw [hiq_eq, hxa_ie] at this; omega
          have hiq_le_2h : iq ≤ 2 * h_idag := by
            by_contra hgt
            have hk_e : k_idag = 2 * h_idag + 2 ∧ iq = 2 * h_idag + 1 := by dsimp [h_idag] at *; omega
            exact hc_ne1 (Finset.mem_filter.mpr ⟨hc_gap, hk_e.1,
              by rw [← hk_e.2, List.getElem?_eq_getElem hiq_lt, hiq_eq]⟩)
          by_cases hmod : iq % 2 = 1
          · -- Subcase B1 (`witB1`)
            set j := (iq + 1) / 2
            have hiq_odd : iq = 2 * j - 1 := by omega
            have hjy_lt : 2 * j < sub_idag.length := by omega
            have hjz_lt : 2 * j + 1 < sub_idag.length := by omega
            set y := sub_idag[2 * j]'hjy_lt
            set z := sub_idag[2 * j + 1]'hjz_lt
            let ej : InternalPopRot := ⟨idag, e_a.s, j, h_idag, rc c, y, z⟩
            have hej_rInt : ej ∈ proc.rInt := by
              rw [Solution.BucketB3PostEscape.Internal57.mem_rInt_iff]
              refine ⟨hidag_lt_len, b1_idag, ?_, hb1_idag, rfl,
                show 1 ≤ j by omega, show j ≤ h_idag by omega,
                by rw [← hiq_odd, List.getElem?_eq_getElem hiq_lt, hiq_eq],
                List.getElem?_eq_getElem hjy_lt, List.getElem?_eq_getElem hjz_lt⟩
              rw [List.getElem?_eq_getElem hidag_lt_len] at hop_idag; injection hop_idag
            have hy_Xhi : y ≤ X.hi := by
              by_contra hy_gt
              exact hc_ne2 (Finset.mem_filter.mpr ⟨hc_gap, j, ⟨by omega, by omega⟩,
                by rw [← hiq_odd, List.getElem?_eq_getElem hiq_lt, hiq_eq],
                y, List.getElem?_eq_getElem hjy_lt, Nat.lt_of_not_le hy_gt⟩)
            have hrc_y : rc c < y := by
              rw [← hiq_eq]
              exact List.pairwise_iff_getElem.mp hpw_sub_idag iq (2 * j) hiq_lt hjy_lt (by omega)
            have hSc_y : (subblock1 subs c).hi < y :=
              hls_gt_hi hc_Gidag y ((hmem_sub_idag y).mp (List.getElem_mem hjy_lt)).1 hrc_y
            have hy_X : y ∈ Finset.Icc X.lo X.hi :=
              Finset.mem_Icc.mpr ⟨le_trans (hsub_c c hc_1K).2.2.1
                (le_trans (hsub_c c hc_1K).2.2.2.1 (le_of_lt hSc_y)), hy_Xhi⟩
            obtain ⟨hq_1K, hy_Sq⟩ := hsub_cover y hy_X
            set q := subblockIndex1 subs y
            have hq_gt : c + 1 ≤ q := by
              by_contra hle
              rcases eq_or_lt_of_le (show q ≤ c by omega) with rfl | hlt
              · have := (Finset.mem_Icc.mp hy_Sq).2; omega
              · have := hsub_lt q c (Finset.mem_Icc.mp hq_1K).1 hlt (Finset.mem_Icc.mp hc_pK).2
                have := (Finset.mem_Icc.mp hy_Sq).2; have := (hsub_c c hc_1K).2.2.2.1; omega
            obtain ⟨hintra, hvxp_q⟩ := same_scale_intra_or_vXp_v4 hValid proc ℓ X hX hp hc_pK
              (Finset.mem_Icc.mpr ⟨hq_gt, (Finset.mem_Icc.mp hq_1K).2⟩)
              hej_rInt heas_Sp hidag_empty hrc_Fin hy_Sq
            have hz_le : z ≤ (subblock1 subs q).hi := by
              by_contra hz_gt; exact hc_not_Fp (hvxp_q (Nat.lt_of_not_le hz_gt)).2
            exact Or.inr (Or.inl ⟨ej, hintra hz_le, heas_Sp, hrc_Fin⟩)
          · -- Subcase B2 (`witB2`)
            set j := iq / 2
            have hiq_even : iq = 2 * j := by omega
            have hjx_lt : 2 * j - 1 < sub_idag.length := by omega
            have hjz_lt : 2 * j + 1 < sub_idag.length := by omega
            set x := sub_idag[2 * j - 1]'hjx_lt
            set z := sub_idag[2 * j + 1]'hjz_lt
            let ej : InternalPopRot := ⟨idag, e_a.s, j, h_idag, x, rc c, z⟩
            have hej_rInt : ej ∈ proc.rInt := by
              rw [Solution.BucketB3PostEscape.Internal57.mem_rInt_iff]
              refine ⟨hidag_lt_len, b1_idag, ?_, hb1_idag, rfl,
                show 1 ≤ j by omega, show j ≤ h_idag by omega,
                List.getElem?_eq_getElem hjx_lt,
                by rw [← hiq_even, List.getElem?_eq_getElem hiq_lt, hiq_eq],
                List.getElem?_eq_getElem hjz_lt⟩
              rw [List.getElem?_eq_getElem hidag_lt_len] at hop_idag; injection hop_idag
            have hxa_x : e_a.x < x := by
              by_contra hle
              exact hc_ne3 (Finset.mem_filter.mpr ⟨hc_gap, j, ⟨by omega, by omega⟩,
                by rw [← hiq_even, List.getElem?_eq_getElem hiq_lt, hiq_eq],
                x, List.getElem?_eq_getElem hjx_lt, Nat.le_of_not_lt hle⟩)
            have hx_rc : x < rc c := by
              rw [← hiq_eq]
              exact List.pairwise_iff_getElem.mp hpw_sub_idag (2 * j - 1) iq hjx_lt hiq_lt (by omega)
            have hrc_z : rc c < z := by
              rw [← hiq_eq]
              exact List.pairwise_iff_getElem.mp hpw_sub_idag iq (2 * j + 1) hiq_lt hjz_lt (by omega)
            have hSca_x : (subblock1 subs c_a).hi < x :=
              (hcorr_a c_a (Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hca_pK).2⟩)).2.2.2
                hca_ls_idag x ((hmem_sub_idag x).mp (List.getElem_mem hjx_lt)).1
                (hra_eq.symm ▸ hxa_x)
            have hSc_z : (subblock1 subs c).hi < z :=
              hls_gt_hi hc_Gidag z ((hmem_sub_idag z).mp (List.getElem_mem hjz_lt)).1 hrc_z
            have hca_1K : c_a ∈ Finset.Icc 1 K_X :=
              Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hca_pK).1; omega,
                (Finset.mem_Icc.mp hca_pK).2⟩
            obtain ⟨hd_1K, hx_Sd⟩ := hsub_cover x (Finset.mem_Icc.mpr
              ⟨le_trans (hsub_c c_a hca_1K).2.2.1
                (le_trans (hsub_c c_a hca_1K).2.2.2.1 (le_of_lt hSca_x)),
               le_trans (le_of_lt hx_rc) (le_trans (Finset.mem_Icc.mp hrc_Fin).2
                (hsub_c c hc_1K).2.2.2.2.1)⟩)
            set d := subblockIndex1 subs x
            have hca_lt_d : c_a < d := by
              by_contra hle
              rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with hd_eq | hlt
              · rw [hd_eq] at hx_Sd; have := (Finset.mem_Icc.mp hx_Sd).2; omega
              · have := hsub_lt d c_a (Finset.mem_Icc.mp hd_1K).1 hlt (Finset.mem_Icc.mp hca_pK).2
                have := (Finset.mem_Icc.mp hx_Sd).2; have := (hsub_c c_a hca_1K).2.2.2.1; omega
            have hd_eq_c : d = c := by
              rcases lt_trichotomy d c with hlt | rfl | hgt
              · exfalso
                have hd_Fp := ((same_scale_intra_or_vXp_v4 hValid proc ℓ X hX hp
                  (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hca_pK).1; omega,
                    (Finset.mem_Icc.mp hd_1K).2⟩)
                  (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hc_pK).2⟩)
                  hej_rInt heas_Sp hidag_empty hx_Sd hrc_Fin).2 hSc_z).2
                have := hFp_lt_cb d hd_Fp (lt_trans hlt hc_lt_cb); omega
              · rfl
              · exfalso
                have hlt_cd : (subblock1 subs c).hi < (subblock1 subs d).lo :=
                  hsub_lt c d (Finset.mem_Icc.mp hc_1K).1 hgt (Finset.mem_Icc.mp hd_1K).2
                have hx_lo : (subblock1 subs d).lo ≤ x := (Finset.mem_Icc.mp hx_Sd).1
                have hrc_hi : rc c ≤ (subblock1 subs c).hi := (Finset.mem_Icc.mp hrc_Fin).2
                omega
            rw [hd_eq_c] at hx_Sd
            have hej_b2 := Solution.BucketB3PostEscape.Internal56.rot_in_s1_or_leafPre
              hValid.2.1 hChain h36_rot ℓ hX hp1 (by have := (Finset.mem_Icc.mp hc_pK).1; omega)
              (Finset.mem_Icc.mp hc_pK).2 hej_rInt heas_Sp hx_Sd hrc_Fin hSc_z
            exact Or.inr (Or.inr (Or.inl ⟨ej, hej_b2, heas_Sp, hrc_Fin⟩))
        · -- Case C (`witC1` / `witC2`)
          have hrc_U : rc c ∈ upperSpineSetV4 proc idag := by
            unfold upperSpineSetV4; rw [hb1_idag]; exact ⟨hrc_ls, Nat.le_of_not_lt hrc_lt_b1⟩
          have hrc_not_U : rc c ∉ upperSpineSetV4 proc istar := by
            unfold upperSpineSetV4; rw [hb1_istar]; rintro ⟨_, hle⟩
            have hlt_cb : (subblock1 subs c).hi < (subblock1 subs c_b).lo :=
              hsub_lt c c_b (by have := (Finset.mem_Icc.mp hc_pK).1; omega) hc_lt_cb
                (Finset.mem_Icc.mp hcb_pK).2
            have hrc_hi : rc c ≤ (subblock1 subs c).hi := (Finset.mem_Icc.mp hrc_Fin).2
            have heb_lo : (subblock1 subs c_b).lo ≤ e_b.x := (Finset.mem_Icc.mp heb_x).1
            omega
          have hrc_gt_Sp : (subblock1 subs p).hi < rc c :=
            lt_of_lt_of_le (hsub_lt p c hp1 (Finset.mem_Icc.mp hc_pK).1 (Finset.mem_Icc.mp hc_pK).2)
              (Finset.mem_Icc.mp hrc_Fin).1
          rcases lt_trichotomy istar idag with hlt | heq | hgt
          · obtain ⟨τ, hτ_Ico, s', hs'_Sp, b_τ, hop_τ, hb_τ, hk_τ, hsub_τ⟩ :=
              (upperSpineSet_transition_v4 hValid proc ℓ X hX hp histar_start (le_of_lt hlt)
                hidag_empty hrc_gt_Sp).1 hrc_not_U hrc_U
            have hτ_len := lt_of_lt_of_le (lt_trans (Finset.mem_Ico.mp hτ_Ico).2 hidag_empty)
              htEmpty_len
            have hp_1K : p ∈ Finset.Icc 1 K_X :=
              Finset.mem_Icc.mpr ⟨hp1, le_trans hp2 (Nat.sub_le _ _)⟩
            have hs'_Icc : s' ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr
              ⟨le_trans hX1 (le_trans (hsub_c p hp_1K).2.2.1 (Finset.mem_Icc.mp hs'_Sp).1),
               le_trans (Finset.mem_Icc.mp hs'_Sp).2 (le_trans (hsub_c p hp_1K).2.2.2.2.1 hXP)⟩
            have hτ_eq := ((hpop_props s' hs'_Icc).2.2 τ hτ_len).mp hop_τ
            subst hτ_eq
            exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨s', hs'_Icc, b_τ, rc c, hs'_Sp, hrc_Fin, hb_τ, hk_τ, hsub_τ⟩)))
          · exact absurd hrc_U (heq ▸ hrc_not_U)
          · obtain ⟨τ, hτ_Ico, hloss⟩ :=
              (upperSpineSet_transition_v4 hValid proc ℓ X hX hp hidag_start (le_of_lt hgt)
                histar_empty hrc_gt_Sp).2 hrc_U hrc_not_U
            have hτ_s := le_trans hidag_start (Finset.mem_Ico.mp hτ_Ico).1
            have hτ_e := lt_trans (Finset.mem_Ico.mp hτ_Ico).2 histar_empty
            obtain ⟨_, _, ⟨m₀, hm₀_Sp, hm₀_min⟩, _, _⟩ := haw τ hτ_s hτ_e
            exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨τ, lt_of_lt_of_le hτ_e htEmpty_len, m₀, hm₀_Sp, rc c, hrc_Fin, hm₀_min, hloss⟩)))
      · -- Case A: ONLY `witA1` (pop rotations are impossible since `v` is the root of `S_c`!)
        obtain ⟨τ, hτ_Ico, c', hc'_Icc, hev⟩ :=
          phaseSummaryBST_eviction_v4 hValid proc ℓ X hX hp hidag_start hidag_empty hc_pi0 hc_Gidag
        have hτ_s := (Finset.mem_Ico.mp hτ_Ico).1
        have hτ_idag := (Finset.mem_Ico.mp hτ_Ico).2
        have hτ_e := lt_trans hτ_idag hidag_empty
        obtain ⟨_, _, ⟨m₀, hm₀_Sp, hm₀_min⟩, _, hpop_Sp⟩ := haw τ hτ_s hτ_e
        rcases hev with ⟨u, v, hop_uprot, _, hv_Sc⟩ | ⟨e, he_rInt, he_step, hex_Sc', hey_Sc, hz_gt⟩
        · exact Or.inl ⟨τ, lt_of_lt_of_le hτ_e htEmpty_len, m₀, hm₀_Sp, u, v, hm₀_min,
            hop_uprot, hv_Sc⟩
        · exfalso
          obtain ⟨hτ_el, _, hop_e_raw, _⟩ :=
            (Solution.BucketB3PostEscape.Internal57.mem_rInt_iff proc e).mp he_rInt
          have hes_Sp : e.s ∈ (subblock1 subs p).toFinset :=
            hpop_Sp e.s (by rw [← he_step, List.getElem?_eq_getElem hτ_el, hop_e_raw])
          have hc'_pK : c' ∈ Finset.Icc (p + 1) K_X := Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hc'_Icc).1,
              by have := (Finset.mem_Icc.mp hc'_Icc).2; have := (Finset.mem_Icc.mp hc_pK).2; omega⟩
          have hc_c'K : c ∈ Finset.Icc (c' + 1) K_X := Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hc'_Icc).2; have := (Finset.mem_Icc.mp hc'_Icc).1; omega,
              (Finset.mem_Icc.mp hc_pK).2⟩
          obtain ⟨he_vXp, hc'_Fp⟩ := (same_scale_intra_or_vXp_v4 hValid proc ℓ X hX hp hc'_pK hc_c'K
            he_rInt hes_Sp (he_step ▸ hτ_e) hex_Sc' hey_Sc).2 hz_gt
          have hc'_lt_c : c' < c := by have := (Finset.mem_Icc.mp hc_c'K).1; omega
          have hc'_le_ca := hFp_lt_cb c' hc'_Fp (lt_trans hc'_lt_c hc_lt_cb)
          rcases eq_or_lt_of_le hc'_le_ca with rfl | hc'_lt_ca
          · have := hea_min e he_vXp hex_Sc'; omega
          · have hex_lt_xa : e.x < e_a.x :=
              lt_of_le_of_lt (Finset.mem_Icc.mp hex_Sc').2
                (lt_of_lt_of_le (hsub_lt c' c_a (by have := (Finset.mem_Icc.mp hc'_pK).1; omega)
                  hc'_lt_ca (Finset.mem_Icc.mp hca_pK).2) (Finset.mem_Icc.mp hea_x).1)
            have hxa_lt_ez : e_a.x < e.z :=
              lt_of_le_of_lt (Finset.mem_Icc.mp hea_x).2
                (lt_of_lt_of_le (hsub_lt c_a c (by have := (Finset.mem_Icc.mp hca_pK).1; omega)
                  hca_lt_c (Finset.mem_Icc.mp hc_pK).2)
                  (le_trans (hsub_c c hc_1K).2.2.2.1 (le_of_lt hz_gt)))
            have hsmax_Icc : sMax proc (subblock1 subs p) ∈ Finset.Icc 1 P := by
              have hp_1K : p ∈ Finset.Icc 1 K_X :=
                Finset.mem_Icc.mpr ⟨hp1, le_trans hp2 (Nat.sub_le _ _)⟩
              have hge := (active_window_basic hValid proc ℓ X hX hp).1
              exact Finset.mem_Icc.mpr
                ⟨le_trans hX1 (le_trans (hsub_c p hp_1K).2.2.1 hge),
                 le_trans hsmax_Sphi (le_trans (hsub_c p hp_1K).2.2.2.2.1 hXP)⟩
            have hex_Icc : e.x ∈ Finset.Icc 1 P :=
              Finset.mem_Icc.mpr ⟨by have := (h36_rot e he_rInt).1; have := (h36_rot e he_rInt).2.1; omega,
                by have := (h36_rot e he_rInt).2.2.1; have := (h36_rot e he_rInt).2.2.2.1
                   have := (h36_rot e he_rInt).2.2.2.2.1; omega⟩
            have hsmax_lt_ex : sMax proc (subblock1 subs p) < e.x :=
              lt_of_le_of_lt hsmax_Sphi
                (lt_of_lt_of_le (hsub_lt p c' hp1 (Finset.mem_Icc.mp hc'_pK).1
                  (Finset.mem_Icc.mp hc'_pK).2) (Finset.mem_Icc.mp hex_Sc').1)
            have hpop_lt := (hpop_mono _ hsmax_Icc _ hex_Icc).1.mp hsmax_lt_ex
            have hxa_ls : e_a.x ∈ leftSpine (proc.treeAt idag) :=
              hra_eq ▸ (hcorr_a c_a (Finset.mem_Icc.mpr ⟨le_rfl,
                (Finset.mem_Icc.mp hca_pK).2⟩)).2.2.1.mp hca_ls_idag
            have hidag_le_pop : idag ≤ proc.popStepIdx e.x := by
              change idag < proc.popStepIdx (sMax proc (subblock1 subs p)) + 1 at hidag_empty
              omega
            exact (h36_rot e he_rInt).2.2.2.2.2.2 idag
              (Finset.mem_Icc.mpr ⟨by omega, hidag_le_pop⟩)
              e_a.x hxa_ls ⟨hex_lt_xa, hxa_lt_ez⟩
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (gapWitnessSetV4 P T proc chain ℓ X p ∩ gapSet)
      (excl1 ∪ excl2 ∪ excl3)
    have h3 := Finset.card_union_le (excl1 ∪ excl2) excl3
    have h4 := Finset.card_union_le excl1 excl2
    omega
  · -- Part (2b): global witness count `totalU ≤ |b3Intra| + |s1Set| + |bLeafPre| + 2 kL + P < 15 P`
    set totalU := ∑ ℓ : Fin M,
      ((chain ℓ.castSucc).map (fun X =>
        let subs := childSubblocks (chain ℓ.succ) X
        ∑ p ∈ Finset.Icc 1 (subs.length - 1), (gapWitnessSetV4 P T proc chain ℓ X p).card)).sum
    obtain ⟨hkRot_le_kL, hkL_lt, hkL_eq⟩ := kL_props_v4 hP proc
    let allW : Finset (Fin M × IntervalBlock × ℕ × ℕ) :=
      Finset.univ.biUnion fun ℓ : Fin M =>
        (chain ℓ.castSucc).toFinset.biUnion fun X =>
          let subs := childSubblocks (chain ℓ.succ) X
          (Finset.Icc 1 (subs.length - 1)).biUnion fun p =>
            (gapWitnessSetV4 P T proc chain ℓ X p).image fun c => (ℓ, X, p, c)
    have hall_card : allW.card = totalU := by
      dsimp only [allW, totalU]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hPart := hChain.2.2.1 ℓ.castSucc
        have hnd : (chain ℓ.castSucc).Nodup :=
          pairwise_hi_lt_lo_nodup (fun B hB => (hPart.1 B hB).2.1)
            (Solution.BucketB3PostEscape.Internal57.consecutiveBlocks_pairwise
              (fun B hB => (hPart.1 B hB).2.1) hPart.2.1)
        rw [Finset.card_biUnion]
        · rw [← sum_toFinset_eq_map_sum _ hnd]
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun p _ =>
              Finset.card_image_of_injective _ fun _ _ h => by
                injection h with _ h; injection h with _ h; injection h
          · intro p₁ _ p₂ _ hne
            refine Finset.disjoint_left.mpr fun _ h1 h2 => ?_
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
            injection heq with _ h; injection h with _ h; injection h with hp _; exact hne hp.symm
        · intro X₁ _ X₂ _ hne
          refine Finset.disjoint_left.mpr fun _ h1 h2 => ?_
          obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
          obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2'
          injection heq with _ h; injection h with hX _; exact hne hX.symm
      · intro ℓ₁ _ ℓ₂ _ hne
        refine Finset.disjoint_left.mpr fun _ h1 h2 => ?_
        obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨_, _, h1''⟩ := Finset.mem_biUnion.mp h1'
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1''
        obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨_, _, h2''⟩ := Finset.mem_biUnion.mp h2'
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2''
        injection heq with hℓ _; exact hne hℓ.symm
    have mem_allW : ∀ {w : Fin M × IntervalBlock × ℕ × ℕ}, w ∈ allW →
        w.2.1 ∈ chain w.1.castSucc ∧
        w.2.2.1 ∈ Finset.Icc 1 ((childSubblocks (chain w.1.succ) w.2.1).length - 1) ∧
        w.2.2.2 ∈ Finset.Icc (w.2.2.1 + 1) (childSubblocks (chain w.1.succ) w.2.1).length ∧
        (witA1 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2 ∨
         witB1 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2 ∨
         witB2 P T proc chain w.1 w.2.1 w.2.2.1 w.2.2.2 ∨
         witC1 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2 ∨
         witC2 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2) := by
      intro w hw
      obtain ⟨ℓ, _, h1⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨X, hXf, h2⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨p, hp, h3⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨c, hcU, rfl⟩ := Finset.mem_image.mp h3
      have hX := List.mem_toFinset.mp hXf
      unfold gapWitnessSetV4 at hcU
      simp only [hX, hp, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_sdiff,
        List.mem_toFinset] at hcU
      obtain ⟨_, h57p, _⟩ := w_lem_5_11 P r M T hValid proc ℓ X hX
      obtain ⟨hs, he, hbk, _, _⟩ := h57p p hp
      have hc_Icc := (hbk _ (Finset.mem_Icc.mpr ⟨le_rfl, le_trans hs he⟩)).2 ▸
        (Solution.BucketB3PostEscape.Internal57.mem_iff_mem_keyFinset _ c).mp
          (Solution.BucketB3PostEscape.Internal57.mem_of_mem_leftSpine hcU.1.1)
      exact ⟨hX, hp, hc_Icc, hcU.2⟩
    have pin_w : ∀ {w₁ w₂ : Fin M × IntervalBlock × ℕ × ℕ} {u v : ℕ},
        w₁ ∈ allW → w₂ ∈ allW →
        u ∈ (subblock1 (childSubblocks (chain w₁.1.succ) w₁.2.1) w₁.2.2.1).toFinset →
        u ∈ (subblock1 (childSubblocks (chain w₂.1.succ) w₂.2.1) w₂.2.2.1).toFinset →
        v ∈ (subblock1 (childSubblocks (chain w₁.1.succ) w₁.2.1) w₁.2.2.2).toFinset →
        v ∈ (subblock1 (childSubblocks (chain w₂.1.succ) w₂.2.1) w₂.2.2.2).toFinset →
        w₁ = w₂ := by
      rintro ⟨ℓ₁, X₁, p₁, c₁⟩ ⟨ℓ₂, X₂, p₂, c₂⟩ u v hw₁ hw₂ hu₁ hu₂ hv₁ hv₂
      obtain ⟨hX₁, hp₁, hc₁, _⟩ := mem_allW hw₁
      obtain ⟨hX₂, hp₂, hc₂, _⟩ := mem_allW hw₂
      exact pin_witness_v4 hValid hX₁ hX₂ hp₁ hp₂ hc₁ hc₂ hu₁ hu₂ hv₁ hv₂
    let WA1 := allW.filter (fun w => witA1 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2)
    let WB1 := allW.filter (fun w => witB1 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2)
    let WB2 := allW.filter (fun w => witB2 P T proc chain w.1 w.2.1 w.2.2.1 w.2.2.2)
    let WC1 := allW.filter (fun w => witC1 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2)
    let WC2 := allW.filter (fun w => witC2 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2)
    have hcov : allW ⊆ WA1 ∪ (WB1 ∪ (WB2 ∪ (WC1 ∪ WC2))) := by
      intro w hw
      rcases (mem_allW hw).2.2.2 with h | h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩))))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h⟩))))
    have hall_sum : allW.card ≤ WA1.card + WB1.card + WB2.card + WC1.card + WC2.card := by
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_union_le WA1 (WB1 ∪ (WB2 ∪ (WC1 ∪ WC2)))
      have h3 := Finset.card_union_le WB1 (WB2 ∪ (WC1 ∪ WC2))
      have h4 := Finset.card_union_le WB2 (WC1 ∪ WC2)
      have h5 := Finset.card_union_le WC1 WC2
      omega
    let uprotFin : Finset ℕ := (Finset.range proc.steps.length).filter (fun τ =>
      (proc.steps[τ]?.elim false (fun | .upperRot _ _ => true | _ => false)) = true)
    have huprot_le : uprotFin.card ≤ proc.kL := by
      have hc : uprotFin.card = proc.kRot :=
        card_range_filter_list_v4 proc.steps (fun | .upperRot _ _ => true | _ => false)
      omega
    have hWA1 : WA1.card ≤ proc.kL := by
      refine le_trans (card_le_of_injOn_v4
        (fun w => if h : witA1 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2 then Classical.choose h else 0)
        (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_)) huprot_le
      · obtain ⟨_, hA⟩ := Finset.mem_filter.mp hw
        simp only [hA, ↓reduceDIte]
        obtain ⟨hτ, _, _, _, _, _, hop, _⟩ := Classical.choose_spec hA
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hτ, by rw [hop]; rfl⟩
      · obtain ⟨hw₁a, h1⟩ := Finset.mem_filter.mp hw₁
        obtain ⟨hw₂a, h2⟩ := Finset.mem_filter.mp hw₂
        simp only [h1, h2, ↓reduceDIte] at heq
        obtain ⟨_, m₁, hm₁, _, v₁, hmin₁, hop₁, hv₁⟩ := Classical.choose_spec h1
        obtain ⟨_, m₂, hm₂, _, v₂, hmin₂, hop₂, hv₂⟩ := Classical.choose_spec h2
        rw [← heq] at hmin₂ hop₂
        rw [hmin₁] at hmin₂; injection hmin₂ with hm; subst hm
        rw [hop₁] at hop₂; injection hop₂ with h; injection h with _ hv; subst hv
        exact pin_w hw₁a hw₂a hm₁ hm₂ hv₁ hv₂
    let dfltRot : InternalPopRot := ⟨0, 0, 0, 0, 0, 0, 0⟩
    have hWB1 : WB1.card ≤ (b3Intra P proc chain).card :=
      card_le_of_injOn_v4
        (fun w => if h : witB1 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2 then Classical.choose h else dfltRot)
        (fun w hw => by
          obtain ⟨_, hB⟩ := Finset.mem_filter.mp hw; simp only [hB, ↓reduceDIte]
          exact (Classical.choose_spec hB).1)
        (fun w₁ hw₁ w₂ hw₂ heq => by
          obtain ⟨hw₁a, h1⟩ := Finset.mem_filter.mp hw₁
          obtain ⟨hw₂a, h2⟩ := Finset.mem_filter.mp hw₂
          simp only [h1, h2, ↓reduceDIte] at heq
          obtain ⟨_, hs₁, hx₁⟩ := Classical.choose_spec h1
          obtain ⟨_, hs₂, hx₂⟩ := Classical.choose_spec h2
          rw [← heq] at hs₂ hx₂; exact pin_w hw₁a hw₂a hs₁ hs₂ hx₁ hx₂)
    have hWB2 : WB2.card ≤ (s1Set P T proc chain).card + (bLeafPre P proc chain).card :=
      le_trans (card_le_of_injOn_v4
        (fun w => if h : witB2 P T proc chain w.1 w.2.1 w.2.2.1 w.2.2.2 then Classical.choose h else dfltRot)
        (fun w hw => by
          obtain ⟨_, hB⟩ := Finset.mem_filter.mp hw; simp only [hB, ↓reduceDIte]
          exact (Classical.choose_spec hB).1)
        (fun w₁ hw₁ w₂ hw₂ heq => by
          obtain ⟨hw₁a, h1⟩ := Finset.mem_filter.mp hw₁
          obtain ⟨hw₂a, h2⟩ := Finset.mem_filter.mp hw₂
          simp only [h1, h2, ↓reduceDIte] at heq
          obtain ⟨_, hs₁, hy₁⟩ := Classical.choose_spec h1
          obtain ⟨_, hs₂, hy₂⟩ := Classical.choose_spec h2
          rw [← heq] at hs₂ hy₂; exact pin_w hw₁a hw₂a hs₁ hs₂ hy₁ hy₂))
        (Finset.card_union_le _ _)
    have hWC1 : WC1.card ≤ P := by
      have hc : (Finset.Icc 1 P).card = P := by rw [Nat.card_Icc]; omega
      exact le_trans (card_le_of_injOn_v4
        (fun w => if h : witC1 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2 then Classical.choose h else 0)
        (fun w hw => by
          obtain ⟨_, hC⟩ := Finset.mem_filter.mp hw; simp only [hC, ↓reduceDIte]
          exact (Classical.choose_spec hC).1)
        (fun w₁ hw₁ w₂ hw₂ heq => by
          obtain ⟨hw₁a, h1⟩ := Finset.mem_filter.mp hw₁
          obtain ⟨hw₂a, h2⟩ := Finset.mem_filter.mp hw₂
          simp only [h1, h2, ↓reduceDIte] at heq
          obtain ⟨_, b₁, v₁, hs₁, hv₁, hb₁, _, hsub₁⟩ := Classical.choose_spec h1
          obtain ⟨_, b₂, v₂, hs₂, hv₂, hb₂, _, hsub₂⟩ := Classical.choose_spec h2
          dsimp only at hsub₁ hsub₂; rw [← heq] at hs₂ hb₂ hsub₂
          rw [hb₁] at hb₂; injection hb₂ with hb; subst hb
          rw [hsub₁] at hsub₂; injection hsub₂ with hv; subst hv
          exact pin_w hw₁a hw₂a hs₁ hs₂ hv₁ hv₂)) (le_of_eq hc)
    let kLFin : Finset ℕ := (Finset.range proc.steps.length).filter (fun τ =>
      (proc.steps[τ]?.elim false (fun | .shift => true | .upperRot _ _ => true | _ => false)) = true)
    have hWC2 : WC2.card ≤ proc.kL :=
      le_trans (card_le_of_injOn_v4
        (fun w => if h : witC2 P proc chain w.1 w.2.1 w.2.2.1 w.2.2.2 then Classical.choose h else 0)
        (fun w hw => by
          obtain ⟨_, hC⟩ := Finset.mem_filter.mp hw; simp only [hC, ↓reduceDIte]
          obtain ⟨hτ, _, _, _, _, _, hcase⟩ := Classical.choose_spec hC
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hτ, ?_⟩
          rcases hcase with ⟨hop, _⟩ | ⟨_, hop⟩ <;> (rw [hop]; rfl))
        (fun w₁ hw₁ w₂ hw₂ heq => by
          obtain ⟨hw₁a, h1⟩ := Finset.mem_filter.mp hw₁
          obtain ⟨hw₂a, h2⟩ := Finset.mem_filter.mp hw₂
          simp only [h1, h2, ↓reduceDIte] at heq
          obtain ⟨_, m₁, hm₁, v₁, hv₁, hmin₁, hc₁⟩ := Classical.choose_spec h1
          obtain ⟨_, m₂, hm₂, v₂, hv₂, hmin₂, hc₂⟩ := Classical.choose_spec h2
          rw [← heq] at hmin₂ hc₂
          rw [hmin₁] at hmin₂; injection hmin₂ with hm; subst hm
          have hv_eq : v₁ = v₂ := by
            rcases hc₁ with ⟨hp₁, hb₁⟩ | ⟨_, hp₁⟩ <;> rcases hc₂ with ⟨hp₂, hb₂⟩ | ⟨_, hp₂⟩
            · rw [hb₁] at hb₂; injection hb₂
            · rw [hp₁] at hp₂; injection hp₂ with h; cases h
            · rw [hp₁] at hp₂; injection hp₂ with h; cases h
            · rw [hp₁] at hp₂; injection hp₂ with h; injection h
          subst hv_eq; exact pin_w hw₁a hw₂a hm₁ hm₂ hv₁ hv₂))
        (le_of_eq ((card_range_filter_list_v4 proc.steps
          (fun | .shift => true | .upperRot _ _ => true | _ => false)).trans hkL_eq.symm))
    have htot_le : totalU ≤ (b3Intra P proc chain).card + (s1Set P T proc chain).card +
        (bLeafPre P proc chain).card + 2 * proc.kL + P := by omega
    have h_intra := (w_lem_5_8 P r M T hValid proc).2.1
    have h_s1 := (w_lem_5_7_base P r M T hValid proc).2.2.1
    have h_lpre : ((bLeafPre P proc chain).card : ℝ) ≤ (P : ℝ) := by
      exact_mod_cast (w_lem_5_6 P hP hM proc chain hChain).1
    have h_kL : (proc.kL : ℝ) < 2 * (P : ℝ) := by exact_mod_cast hkL_lt
    have h_tot_R : (totalU : ℝ) ≤
        ((b3Intra P proc chain).card : ℝ) + ((s1Set P T proc chain).card : ℝ) +
        ((bLeafPre P proc chain).card : ℝ) + 2 * (proc.kL : ℝ) + (P : ℝ) := by
      exact_mod_cast htot_le
    have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
    have h_lt_R : (totalU : ℝ) < ((15 * P : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨htot_le, by exact_mod_cast h_lt_R⟩


/-! ## 7. Lemma 5.13: Same-Scale Rotations (`lem_5_13_bucket_same_scale_v4`) -/

/-- **Lemma 5.13** (`lem:bucket-b3-exit`, `main_v4.tex`):
Partition of `sameScaleRotations` into confined/exiting and exiting into core/late,
plus `leadSum ≤ |sameScaleCoreExit|` and explicit `C_casc`-parametric bounds. -/
theorem lem_5_13_bucket_same_scale_v4 (C_casc : ℝ) (hCcasc : IsCascadeBoundConst C_casc)
    (P r M : ℕ) (T : ScaleTree) (hValid : ValidScaleTree P r M T)
    (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    let leadSum := ∑ ℓ : Fin M,
      ((chain ℓ.castSucc).map (fun X =>
        let subs := childSubblocks (chain ℓ.succ) X
        ∑ p ∈ Finset.Icc 1 (subs.length - 1),
          (sameScaleLeadExit P proc chain (ℓ.val + 1) X p).card)).sum
    (sameScaleRotations P proc chain).card =
      (sameScaleConfined P proc chain).card + (sameScaleExiting P proc chain).card ∧
    (sameScaleExiting P proc chain).card =
      (sameScaleCoreExit P proc chain).card + (sameScaleLateExit P proc chain).card ∧
    leadSum ≤ (sameScaleCoreExit P proc chain).card ∧
    (leadSum : ℝ) < (9 * C_casc + 341) * (P : ℝ) ∧
    ((sameScaleExiting P proc chain).card : ℝ) < (9 * C_casc + 341) * (P : ℝ) ∧
    ((sameScaleRotations P proc chain).card : ℝ) < (9 * C_casc + 348) * (P : ℝ) ∧
    (C_casc ≤ 18 →
      (leadSum : ℝ) < 503 * (P : ℝ) ∧
      ((sameScaleRotations P proc chain).card : ℝ) < 510 * (P : ℝ) ∧
      ((sameScaleRotations P proc chain).card : ℝ) < 544 * (P : ℝ)) := by
  dsimp only
  set chain := scaleTreePartitionChain T P M
  set leadSum := ∑ ℓ : Fin M,
    ((chain ℓ.castSucc).map (fun X =>
      let subs := childSubblocks (chain ℓ.succ) X
      ∑ p ∈ Finset.Icc 1 (subs.length - 1),
        (sameScaleLeadExit P proc chain (ℓ.val + 1) X p).card)).sum
  have hP : 1 ≤ P := hValid.1
  have hChain := Solution.BucketB3PostEscape.Internal57.validScaleTree_chain hValid
  obtain ⟨hb3_split, hexit_lt, hb3_lt⟩ :=
    w_lem_5_13_base C_casc hCcasc P r M T hValid proc
  have hdisj_exit : Disjoint (b3ExitAct P proc chain) (b3ExitPost P proc chain) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    simp only [b3ExitAct, b3ExitPost, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h1⟩; rcases h2 with ⟨_, h2⟩
    split_ifs at h1 h2 with h
    omega
  have hunion_exit : b3Exit P proc chain = b3ExitAct P proc chain ∪ b3ExitPost P proc chain := by
    ext e
    constructor
    · intro he
      have hℓ_le : partSepScale P chain e.x e.y ≤ M := by
        simp only [b3Exit, Finset.mem_filter] at he
        split_ifs at he with h
        · exact h.2
        · exact he.2.elim
      by_cases hlt : e.stepIdx <
          tauEmpty proc (blockAt (chain ⟨partSepScale P chain e.x e.y, Nat.lt_succ_of_le hℓ_le⟩) e.s)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, ?_⟩)
        dsimp only; simp only [hℓ_le, ↓reduceDIte]; exact hlt
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, ?_⟩)
        dsimp only; simp only [hℓ_le, ↓reduceDIte]; omega
    · intro he
      rcases Finset.mem_union.mp he with h | h <;> exact (Finset.mem_filter.mp h).1
  have hexit_split : (sameScaleExiting P proc chain).card =
      (sameScaleCoreExit P proc chain).card + (sameScaleLateExit P proc chain).card := by
    change (b3Exit P proc chain).card =
      (b3ExitAct P proc chain).card + (b3ExitPost P proc chain).card
    rw [hunion_exit, Finset.card_union_of_disjoint hdisj_exit]
  have hlead_le_core : leadSum ≤ (sameScaleCoreExit P proc chain).card := by
    change leadSum ≤ (b3ExitAct P proc chain).card
    have hdisj_all :
        (Finset.univ.biUnion fun ℓ : Fin M =>
          (chain ℓ.castSucc).toFinset.biUnion fun X =>
            let subs := childSubblocks (chain ℓ.succ) X
            (Finset.Icc 1 (subs.length - 1)).biUnion fun p =>
              vXp P proc chain (ℓ.val + 1) X p) ⊆ b3ExitAct P proc chain := by
      intro e he
      obtain ⟨ℓ, _, he₁⟩ := Finset.mem_biUnion.mp he
      obtain ⟨X, _, he₂⟩ := Finset.mem_biUnion.mp he₁
      obtain ⟨p, _, he₃⟩ := Finset.mem_biUnion.mp he₂
      unfold vXp at he₃
      split_ifs at he₃ with h
      · exact (Finset.mem_filter.mp he₃).1
      · simp at he₃
    have hcard_le : leadSum ≤
        (Finset.univ.biUnion fun ℓ : Fin M =>
          (chain ℓ.castSucc).toFinset.biUnion fun X =>
            let subs := childSubblocks (chain ℓ.succ) X
            (Finset.Icc 1 (subs.length - 1)).biUnion fun p =>
              vXp P proc chain (ℓ.val + 1) X p).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_le_sum fun ℓ _ => ?_
        have hPart := hChain.2.2.1 ℓ.castSucc
        have hnd : (chain ℓ.castSucc).Nodup :=
          pairwise_hi_lt_lo_nodup (fun B hB => (hPart.1 B hB).2.1)
            (Solution.BucketB3PostEscape.Internal57.consecutiveBlocks_pairwise
              (fun B hB => (hPart.1 B hB).2.1) hPart.2.1)
        rw [Finset.card_biUnion]
        · rw [← sum_toFinset_eq_map_sum _ hnd]
          refine Finset.sum_le_sum fun X hX_fin => ?_
          have hX : X ∈ chain ℓ.castSucc := List.mem_toFinset.mp hX_fin
          rw [Finset.card_biUnion]
          · refine Finset.sum_le_sum fun p _ => ?_
            exact Finset.card_le_card (leadExitSet_sub_vXp proc chain (ℓ.val + 1) X p)
          · intro p₁ hp₁ p₂ hp₂ hpne
            refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
            have hℓ_ok : 1 ≤ ℓ.val + 1 ∧ ℓ.val + 1 ≤ M := ⟨by omega, by omega⟩
            unfold vXp at h1 h2
            simp only [hℓ_ok, and_self, ↓reduceDIte, Finset.mem_filter] at h1 h2
            obtain ⟨_, _, _, _, hsub_c, _, _, _, _, _⟩ :=
              Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X hX
            have hK := Solution.BucketB3PostEscape.Internal57.validScaleTree_K_X_ge_two hValid ℓ X hX
            have hi1 := ((hsub_c p₁ (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hp₁).1,
                le_trans (Finset.mem_Icc.mp hp₁).2 (Nat.sub_le _ _)⟩)).2.2.2.2.2
              e.s h1.2.2).1
            have hi2 := ((hsub_c p₂ (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hp₂).1,
                le_trans (Finset.mem_Icc.mp hp₂).2 (Nat.sub_le _ _)⟩)).2.2.2.2.2
              e.s h2.2.2).1
            exact hpne (hi1.symm.trans hi2)
        · intro X₁ hX₁ X₂ hX₂ hXne
          refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
          obtain ⟨p₁, hp₁, he₁⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨p₂, hp₂, he₂⟩ := Finset.mem_biUnion.mp h2
          have hℓ_ok : 1 ≤ ℓ.val + 1 ∧ ℓ.val + 1 ≤ M := ⟨by omega, by omega⟩
          unfold vXp at he₁ he₂
          simp only [hℓ_ok, and_self, ↓reduceDIte, Finset.mem_filter] at he₁ he₂
          obtain ⟨_, _, _, _, hsub₁, _, _, _, _, _⟩ :=
            Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X₁
              (List.mem_toFinset.mp hX₁)
          obtain ⟨_, _, _, _, hsub₂, _, _, _, _, _⟩ :=
            Solution.BucketB3PostEscape.Internal57.subblock1_props hValid ℓ X₂
              (List.mem_toFinset.mp hX₂)
          have hb1 := ((hsub₁ p₁ (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hp₁).1,
              le_trans (Finset.mem_Icc.mp hp₁).2 (Nat.sub_le _ _)⟩)).2.2.2.2.2
            e.s he₁.2.2).2.2
          have hb2 := ((hsub₂ p₂ (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hp₂).1,
              le_trans (Finset.mem_Icc.mp hp₂).2 (Nat.sub_le _ _)⟩)).2.2.2.2.2
            e.s he₂.2.2).2.2
          exact hXne (hb1.symm.trans hb2)
      · intro ℓ₁ _ ℓ₂ _ hℓne
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨_, _, he₁⟩ := Finset.mem_biUnion.mp h1'
        obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨_, _, he₂⟩ := Finset.mem_biUnion.mp h2'
        unfold vXp at he₁ he₂
        have hok₁ : 1 ≤ ℓ₁.val + 1 ∧ ℓ₁.val + 1 ≤ M := ⟨by omega, by omega⟩
        have hok₂ : 1 ≤ ℓ₂.val + 1 ∧ ℓ₂.val + 1 ≤ M := ⟨by omega, by omega⟩
        simp only [hok₁, hok₂, and_self, ↓reduceDIte, Finset.mem_filter] at he₁ he₂
        exact hℓne (Fin.ext (by omega))
    exact le_trans hcard_le (Finset.card_le_card hdisj_all)
  have hlead_lt : (leadSum : ℝ) < (9 * C_casc + 341) * (P : ℝ) := by
    have hle : (leadSum : ℝ) ≤ ((sameScaleExiting P proc chain).card : ℝ) := by
      exact_mod_cast (show leadSum ≤ (sameScaleExiting P proc chain).card by omega)
    exact lt_of_le_of_lt hle hexit_lt
  refine ⟨hb3_split, hexit_split, hlead_le_core, hlead_lt, hexit_lt, hb3_lt, fun hC18 => ?_⟩
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  change (leadSum : ℝ) < 503 * (P : ℝ) ∧
    ((b3 P proc chain).card : ℝ) < 510 * (P : ℝ) ∧
    ((b3 P proc chain).card : ℝ) < 544 * (P : ℝ)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩


/-! ## 8. Lemma 5.14: Descending Rotations (`lem_5_14_bucket_descending_v4`) -/

/-- **Lemma 5.14** (`lem:bucket-b2`, `main_v4.tex`):
Existing `s2Set` and `b2` bounds plus the exact `main_v4.tex` inequality
`|descendingRotations| ≤ P + r (5 P + |sameScaleRotations|)` and `C_casc`-parametric bounds. -/
theorem lem_5_14_bucket_descending_v4 (C_casc : ℝ) (hCcasc : IsCascadeBoundConst C_casc)
    (P r M : ℕ) (T : ScaleTree) (hValid : ValidScaleTree P r M T)
    (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    let s2 := s2Set P T proc chain
    s2 ⊆ descendingRotations P proc chain ∧
    s2.card ≤ P + 2 * sigmaScaleTree T chain ∧
    (s2.card : ℝ) < (26 : ℝ) / 25 * (P : ℝ) ∧
    s2.card < 2 * P ∧
    (descendingRotations P proc chain).card ≤
      P + r * (s2.card + (eEnter P T proc chain).card + (sameScaleRotations P proc chain).card) ∧
    (descendingRotations P proc chain).card ≤
      P + r * (5 * P + (sameScaleRotations P proc chain).card) ∧
    ((descendingRotations P proc chain).card : ℝ) < (9 * C_casc + 353) * (r : ℝ) * (P : ℝ) ∧
    ((descendingRotations P proc chain).card : ℝ) < (9 * C_casc + 388) * (r : ℝ) * (P : ℝ) ∧
    (C_casc ≤ 18 →
      ((descendingRotations P proc chain).card : ℝ) < 515 * (r : ℝ) * (P : ℝ) ∧
      ((descendingRotations P proc chain).card : ℝ) < 550 * (r : ℝ) * (P : ℝ)) := by
  dsimp only
  have hP : 1 ≤ P := hValid.1
  have hr : 1 ≤ r := hValid.2.1.1
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨hs2_sub, hs2_le, hs2_real, hb2_le, hb2_real⟩ :=
    w_lem_5_14_base C_casc hCcasc P r M T hValid proc
  have hee_real := (w_lem_5_7_base P r M T hValid proc).2.2.2.2.2.2.2
  have hs2_lt_2P : (s2Set P T proc (scaleTreePartitionChain T P M)).card < 2 * P := by
    have : ((s2Set P T proc (scaleTreePartitionChain T P M)).card : ℝ) < ((2 * P : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hee_lt_3P : (eEnter P T proc (scaleTreePartitionChain T P M)).card < 3 * P := by
    have : ((eEnter P T proc (scaleTreePartitionChain T P M)).card : ℝ) < ((3 * P : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hb2_5P : (descendingRotations P proc (scaleTreePartitionChain T P M)).card ≤
      P + r * (5 * P + (sameScaleRotations P proc (scaleTreePartitionChain T P M)).card) := by
    change (b2 P proc (scaleTreePartitionChain T P M)).card ≤
      P + r * (5 * P + (b3 P proc (scaleTreePartitionChain T P M)).card)
    refine le_trans hb2_le (Nat.add_le_add_left (Nat.mul_le_mul_left r ?_) P)
    omega
  have hC18_bound : C_casc ≤ 18 →
      ((b2 P proc (scaleTreePartitionChain T P M)).card : ℝ) < 515 * (r : ℝ) * (P : ℝ) ∧
      ((b2 P proc (scaleTreePartitionChain T P M)).card : ℝ) < 550 * (r : ℝ) * (P : ℝ) := by
    intro hC18
    have hrP : (0 : ℝ) < (r : ℝ) * (P : ℝ) := mul_pos hrR hPR
    have h1 : (9 * C_casc + 353) * ((r : ℝ) * (P : ℝ)) ≤ 515 * ((r : ℝ) * (P : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hrP)
    have h2 : (515 : ℝ) * ((r : ℝ) * (P : ℝ)) ≤ 550 * ((r : ℝ) * (P : ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hrP)
    exact ⟨by linarith [hb2_real], by linarith [hb2_real]⟩
  refine ⟨hs2_sub, hs2_le, hs2_real, hs2_lt_2P, hb2_le, hb2_5P, hb2_real,
    by
      change ((b2 P proc (scaleTreePartitionChain T P M)).card : ℝ) < _
      have hrP : (0 : ℝ) < (r : ℝ) * (P : ℝ) := mul_pos hrR hPR
      nlinarith,
    hC18_bound⟩


/-! ## 9. Theorem 5.2: `C_casc`-Parametric Pass Bound (`thm_5_2_mod3_pass_of_casc`) -/

/-- **Theorem 5.2** (`thm:mod3-pass`, `C_casc`-parametric):
Given any cascade-bound constant `C_casc` (`IsCascadeBoundConst C_casc`), the multi-scale
contraction pass holds with explicit constant `C_pass = 18 * C_casc + 706` (giving `1030`
for `C_casc = 18`), together with the elementary bisection bound `J(H) ≤ P (⌈log_2 P⌉ - 1)`. -/
theorem thm_5_2_mod3_pass_of_casc (C_casc : ℝ) (hCcasc : IsCascadeBoundConst C_casc) :
    let C_pass : ℝ := 18 * C_casc + 706
    0 < C_pass ∧
    ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
      (∀ (r M : ℕ) (T : ScaleTree), ValidScaleTree P r M T →
        let leaves := scaleTreePartitionChain T P M (Fin.last M)
        (∀ Q ∈ leaves, 1 ≤ Q.size ∧ Q.size < 2 * scaleS T P M) ∧
        (leaves.map IntervalBlock.size).sum = P ∧
        ∃ subProcs : (Q : IntervalBlock) → Q ∈ leaves → FoldedPopProcess Q.size,
          (proc.J : ℝ) ≤
            C_pass * (r : ℝ) * (P : ℝ) +
              ((leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum : ℝ)) ∧
      proc.J ≤ P * (Nat.clog 2 P - 1) := by
  dsimp only
  have hCcasc_pos : 0 < C_casc := hCcasc.1
  obtain ⟨_, _, hpass_base⟩ :=
    Solution.BucketB2Pass.thm_2_5_mod3_pass
      (@w_lem_3_8) ⟨C_casc, hCcasc⟩ (@w_lem_5_4_base) (@w_lem_5_6)
      (@w_lem_5_7_base) (@w_lem_5_13_base)
  refine ⟨by linarith, fun P hP proc => ⟨?_, (hpass_base P hP proc).2⟩⟩
  intro r M T hValid
  set chain := scaleTreePartitionChain T P M
  set leaves := chain (Fin.last M)
  have hr1 : 1 ≤ r := hValid.2.1.1
  have hM1 : 1 ≤ M := hValid.2.1.2.1
  have hChain := Solution.BucketB3PostEscape.Internal57.validScaleTree_chain hValid
  have hSizes := ((hpass_base P hP proc).1 r M T hValid).1
  obtain ⟨hlpre_le, hexit_le, _, hSum, _, subProcs, hact_eq, _⟩ :=
    w_lem_5_6 P hP hM1 proc chain hChain
  refine ⟨hSizes, hSum, subProcs, ?_⟩
  have hpart := (v4_rotation_partition P hP hM1 proc chain hChain).2.2.2.2.2.2.2
  have hleaf_card : (leafRotations P proc chain).card ≤
      P + (leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum := by
    have h1 := Finset.card_union_le (bLeafExit P proc chain) (bLeafAct P proc chain)
    change (bLeafExit P proc chain ∪ bLeafAct P proc chain).card ≤ _
    exact le_trans h1 (hact_eq ▸ Nat.add_le_add_right hexit_le _)
  have hclimb_card : (climbingRotations P proc chain).card ≤
      (b1 P proc chain).card + (bLeafPre P proc chain).card :=
    Finset.card_union_le _ _
  have hb1 : ((b1 P proc chain).card : ℝ) ≤ 3 * (r : ℝ) * (P : ℝ) := by
    exact_mod_cast le_of_lt (w_lem_5_7_base P r M T hValid proc).2.2.2.2.2.1
  have hb3 := le_of_lt (w_lem_5_13_base C_casc hCcasc P r M T hValid proc).2.2
  have hb2 := le_of_lt (w_lem_5_14_base C_casc hCcasc P r M T hValid proc).2.2.2.2
  have hJR : (proc.J : ℝ) ≤
      ((leafRotations P proc chain).card : ℝ) +
      ((b1 P proc chain).card : ℝ) + ((bLeafPre P proc chain).card : ℝ) +
      ((b3 P proc chain).card : ℝ) + ((b2 P proc chain).card : ℝ) := by
    have : proc.J ≤ (leafRotations P proc chain).card +
        (b1 P proc chain).card + (bLeafPre P proc chain).card +
        (b3 P proc chain).card + (b2 P proc chain).card := by
      change proc.J = (leafRotations P proc chain).card +
        (climbingRotations P proc chain).card +
        (b3 P proc chain).card + (b2 P proc chain).card at hpart
      omega
    exact_mod_cast this
  have hleafR : ((leafRotations P proc chain).card : ℝ) ≤
      (P : ℝ) + (((leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum : ℕ) : ℝ) := by
    exact_mod_cast hleaf_card
  have hlpreR : ((bLeafPre P proc chain).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hlpre_le
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hPR : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hExtra : (9 * C_casc + 350) * (P : ℝ) ≤ (9 * C_casc + 350) * (r : ℝ) * (P : ℝ) := by
    nlinarith
  have hsum_cast :
      (((leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum : ℕ) : ℝ) =
      (leaves.attach.map (fun ⟨Q, hQ⟩ => ((subProcs Q hQ).J : ℝ))).sum := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  linarith

end Solution.V4Pass

end
