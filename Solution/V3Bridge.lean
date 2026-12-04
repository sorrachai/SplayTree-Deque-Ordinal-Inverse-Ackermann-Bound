module

public import Challenge.HelperDefinitions
public import Solution.Ackermann
public import Solution.BSTProjections
public import Solution.FoldedLaws
public import Solution.TamariPreorder
public import Solution.Contraction
public import Solution.ScaleWeights
public import Solution.Cascades
public import Solution.KeyAssignmentSpine
public import Solution.EmptyingMod1
public import Solution.BucketLeafB1
public import Solution.BucketB3PostEscape
public import Solution.BucketB3GapsExit
public import Solution.BucketB2Pass

/-!
# `main_v3.tex` Bridge and Add-On Proofs

Proves the statements added or sharpened in `main_v3.tex` on top of the pre-built
`Solution.*` modules (without modifying any existing `Challenge/*.lean` or `Solution/*.lean`
file and without importing `ChallengeMain`, `ChallengeHelpers`, or `ChallengeStandalone`):

1. Standing `x = 0` conventions (`α_0(0) = α_r(0) = α_ω(0) = 1`) and `A_k(1) ≥ 2^{2^k}`
   (`k ≥ 4`) for `lem_A_1_ack_basic` and `prop_1_2_omega_properties`;
2. **Observation 5.3** (`obs_5_3_scale_floor`): minimum scale floors `i_ℓ ≥ 5`,
   `N_ℓ ≥ 25 w_ℓ ≥ 100`, `N_{ℓ-1} ≥ 2 N_ℓ ≥ 200`;
3. **Lemma 5.4** (`lem_5_4_tree_weights`): per-depth internal-node weight sum
   `≤ 2^{-δ}` (strict for `δ ≥ 1`);
4. **Fact 5.5** (`fact_5_5_ultrametric`): `sep(a, c) = min(sep(a, b), sep(b, c))`;
5. **Theorem 3.2** (`thm_3_2_mod1_reduction_11`): explicit constant `C_red = 11`;
6. **Theorem 6.1** (`thm_6_1_mod4_contraction_v3`): explicit `C₀ = 6` constants
   (`36^r`, `6^r`, `216^r`, `2^36`);
7. **Observation 6.2** (`obs_6_2_build_valid`): termination `M ≤ ⌊log_2 P⌋`, exact
   uniform leaf depth `r`, and target-size validity for `BuildScaleTree`;
8. **Section 2 Warm-Up** (`warmup_pettie_alpha_star`, `warmup_height1_flat_bound`,
   `warmup_reset_trace_r2`).
-/

public section

namespace Solution.V3Bridge

open SplayTree

/-! ## 1. Ackermann `2^{2^k}` lower bound and `x = 0` conventions -/

theorem alpha0_zero : alpha0 0 = 1 := by
  have hmem : 1 ∈ {k : ℕ | 1 ≤ k ∧ 0 ≤ ackermann k 1} := ⟨le_rfl, Nat.zero_le _⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1

theorem alphaHierarchy_zero (r : ℕ) : alphaHierarchy r 0 = 1 := by
  cases r with
  | zero => exact alpha0_zero
  | succ r => simp [alphaHierarchy, starIterate]

theorem alphaOmega_zero : alphaOmega 0 = 1 := by
  have hmem : 1 ∈ {r : ℕ | 1 ≤ r ∧ alphaHierarchy r 0 ≤ 2} := by
    simp [alphaHierarchy_zero]
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1

private theorem ackermann_row2_ge_pow_pow :
    ∀ j : ℕ, 1 ≤ j → 2 ^ (2 ^ j) ≤ ackermann 2 j := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases j with _ | j
    · decide
    · have hj1 : 1 ≤ j + 1 := by omega
      have hih := ih hj1
      have hstep : ackermann 2 (j + 2) = 2 ^ ackermann 2 (j + 1) := by
        simp [ackermann, ackermannStep]
      rw [hstep]
      have hlin : j + 2 ≤ 2 ^ (j + 1) := by
        have hgen : ∀ n : ℕ, n + 2 ≤ 2 ^ (n + 1) := by
          intro n
          induction n with
          | zero => norm_num
          | succ m ihm =>
            have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
            omega
        exact hgen j
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hlin))
        (Nat.pow_le_pow_right (by norm_num) hih)

private theorem ackermann_row_mono_ge :
    ∀ (a b j : ℕ), 1 ≤ j → a ≤ b → ackermann a j ≤ ackermann b j := by
  have hA1 := Solution.Ackermann.lem_A_1_ack_basic
  have hstep := hA1.1.2.2.1
  intro a b j hj hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · exact le_trans (ih h) (hstep (b + 1) j (by omega) hj).1
    · have : a = b + 1 := by omega
      subst this; exact le_rfl

private theorem ackermann_col_mono_le (i j₁ j₂ : ℕ) (h1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    ackermann i j₁ ≤ ackermann i j₂ := by
  by_cases hlt : j₁ = j₂
  · subst hlt; exact le_rfl
  · exact le_of_lt (Solution.Ackermann.lem_A_1_ack_basic.1.2.1 i j₁ j₂ h1 (by omega))

private theorem ackermann_col1_step (k : ℕ) :
    ackermann (k + 3) 1 = ackermann (k + 1) (ackermann (k + 2) 1) := rfl

theorem ackermann_col1_ge_pow_pow (k : ℕ) (hk : 4 ≤ k) :
    2 ^ (2 ^ k) ≤ ackermann k 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have hA1 := Solution.Ackermann.lem_A_1_ack_basic
  have h_unfold : ackermann (m + 4) 1 = ackermann (m + 2) (ackermann (m + 3) 1) :=
    ackermann_col1_step (m + 1)
  have hpow : 2 ^ (m + 3) ≤ ackermann (m + 3) 1 := hA1.1.2.2.2.1 (m + 3) (by omega)
  have hlin : m + 4 ≤ 2 ^ (m + 3) := by
    have hgen : ∀ n : ℕ, n + 4 ≤ 2 ^ (n + 3) := by
      intro n
      induction n with
      | zero => norm_num
      | succ t iht =>
        have hstep : 2 ^ (t + 1 + 3) = 2 * 2 ^ (t + 3) := by
          rw [show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ']
        rw [hstep]; omega
    exact hgen m
  have hmid : m + 4 ≤ ackermann (m + 3) 1 := le_trans hlin hpow
  rw [h_unfold]
  exact le_trans (ackermann_row2_ge_pow_pow (m + 4) (by omega))
    (le_trans (ackermann_col_mono_le 2 (m + 4) (ackermann (m + 3) 1) (by omega) hmid)
      (ackermann_row_mono_ge 2 (m + 2) (ackermann (m + 3) 1) (by omega) (by omega)))

theorem alpha0_pos (n : ℕ) : 1 ≤ alpha0 n := by
  have hne : {k : ℕ | 1 ≤ k ∧ n ≤ ackermann k 1}.Nonempty := by
    rcases n with _ | n
    · exact ⟨1, le_rfl, Nat.zero_le _⟩
    · refine ⟨n + 1, by omega, ?_⟩
      have hpow := Solution.Ackermann.lem_A_1_ack_basic.1.2.2.2.1 (n + 1) (by omega)
      exact le_trans (le_of_lt Nat.lt_two_pow_self) hpow
  exact (Nat.sInf_mem hne).1

theorem alpha0_spec_le (n : ℕ) : n ≤ ackermann (alpha0 n) 1 := by
  have hne : {k : ℕ | 1 ≤ k ∧ n ≤ ackermann k 1}.Nonempty := by
    rcases n with _ | n
    · exact ⟨1, le_rfl, Nat.zero_le _⟩
    · refine ⟨n + 1, by omega, ?_⟩
      have hpow := Solution.Ackermann.lem_A_1_ack_basic.1.2.2.2.1 (n + 1) (by omega)
      exact le_trans (le_of_lt Nat.lt_two_pow_self) hpow
  exact (Nat.sInf_mem hne).2

theorem alpha0_le_of_le_ack (n k : ℕ) (hk : 1 ≤ k) (h : n ≤ ackermann k 1) :
    alpha0 n ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

theorem alpha0_eq_of_between (n k : ℕ) (hk : 1 ≤ k)
    (hlt : ackermann k 1 < n) (hle : n ≤ ackermann (k + 1) 1) :
    alpha0 n = k + 1 := by
  apply le_antisymm
  · exact alpha0_le_of_le_ack n (k + 1) (by omega) hle
  · by_contra hlt'
    have ha : alpha0 n ≤ k := by omega
    have hpos := alpha0_pos n
    have hle1 : ackermann (alpha0 n) 1 ≤ ackermann k 1 :=
      ackermann_row_mono_ge (alpha0 n) k 1 (by omega) ha
    have hspec := alpha0_spec_le n
    omega

theorem alphaOmega_mono_nat (m n : ℕ) (hmn : m ≤ n) :
    alphaOmega m ≤ alphaOmega n := by
  have hp := Solution.Ackermann.prop_1_3_omega_properties
  rcases m with _ | m
  · rw [alphaOmega_zero]
    rcases n with _ | n
    · rw [alphaOmega_zero]
    · have h1 := hp.2.1.2.2 1 (by omega) (by
        have := Solution.Ackermann.lem_A_1_ack_basic.1.2.2.2.1 4 (by omega)
        omega)
      have hmono := hp.1 1 (n + 1) (by omega) (by omega)
      omega
  · exact hp.1 (m + 1) n (by omega) hmn

theorem alphaOmega_eq_one_le_A4 (n : ℕ) (hn : n ≤ ackermann 4 1) :
    alphaOmega n = 1 := by
  rcases n with _ | n
  · exact alphaOmega_zero
  · exact Solution.Ackermann.prop_1_3_omega_properties.2.1.2.2 (n + 1) (by omega) hn

theorem prop_1_2_omega_properties :
    (alpha0 0 = 1 ∧ (∀ r : ℕ, alphaHierarchy r 0 = 1) ∧ alphaOmega 0 = 1) ∧
    (∀ m n : ℕ, m ≤ n → alphaOmega m ≤ alphaOmega n) ∧
    (ackermann 4 1 = ackermann 2 16 ∧ 2 ^ 65536 < ackermann 2 16 ∧
      ∀ n : ℕ, n ≤ ackermann 4 1 → alphaOmega n = 1) ∧
    (∀ M : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → M ≤ alphaOmega n) ∧
    (∀ r : ℕ, 1 ≤ r →
      (∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → 2 ^ alphaOmega n < alphaHierarchy r n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        (alphaOmega n : ℝ) ≤ ε * (alphaHierarchy r n : ℝ))) ∧
    (∀ n : ℕ, 1 ≤ n →
      alphaOmegaDiag n ≤ alphaOmega n + 1 ∧ alphaOmega n ≤ alphaOmegaDiag n + 2) := by
  have hp := Solution.Ackermann.prop_1_3_omega_properties
  exact ⟨⟨alpha0_zero, alphaHierarchy_zero, alphaOmega_zero⟩,
    alphaOmega_mono_nat,
    ⟨hp.2.1.1, hp.2.1.2.1, alphaOmega_eq_one_le_A4⟩,
    hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

/-! ## 2. Observation 5.3: Minimum Scale Floors (`obs:scale-floor`) -/

mutual
  private theorem leafEntries_coords_pos :
      ∀ (T : ScaleTree) (e : ℕ × List ℕ), e ∈ T.leafEntries → ∀ c ∈ e.2, 1 ≤ c
    | .leaf s, e, he, c, hc => by
      simp [ScaleTree.leafEntries] at he; subst he; simp at hc
    | .internal cs, e, he, c, hc =>
      leafEntriesChildren_coords_pos 1 cs (by omega) e he c hc

  private theorem leafEntriesChildren_coords_pos :
      ∀ (c₀ : ℕ) (cs : List ScaleTree), 1 ≤ c₀ →
        ∀ e ∈ ScaleTree.leafEntriesChildren c₀ cs, ∀ c ∈ e.2, 1 ≤ c
    | _, [], _, e, he, _, _ => by simp [ScaleTree.leafEntriesChildren] at he
    | c₀, ch :: rs, hc₀, e, he, c, hc => by
      simp only [ScaleTree.leafEntriesChildren, List.mem_append, List.mem_map] at he
      rcases he with ⟨⟨s, ad⟩, hm, rfl⟩ | htl
      · rcases List.mem_cons.mp hc with rfl | hcr
        · exact hc₀
        · exact leafEntries_coords_pos ch ⟨s, ad⟩ hm c hcr
      · exact leafEntriesChildren_coords_pos (c₀ + 1) rs (by omega) e htl c hc
end

private theorem find?_fst_eq_of_nodup (entries : List (ℕ × List ℕ))
    (hnd : (entries.map Prod.fst).Nodup) {s : ℕ} {addr : List ℕ}
    (hmem : (s, addr) ∈ entries) :
    entries.find? (fun e => e.1 == s) = some (s, addr) := by
  induction entries with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · simp [List.find?]
    · have hne : hd.1 ≠ s := by
        intro heq
        exact hnd.1 (heq ▸ List.mem_map.mpr ⟨(s, addr), htl, rfl⟩)
      have hb : (hd.1 == s) = false := beq_false_of_ne hne
      simp [List.find?, hb, ih hnd.2 htl]

private theorem scaleS_pos_of_pos (T : ScaleTree) (P : ℕ) (hP : 1 ≤ P) :
    ∀ ℓ : ℕ, 1 ≤ scaleS T P ℓ := by
  intro ℓ
  induction ℓ with
  | zero => exact hP
  | succ k ih =>
    simp only [scaleS]
    have hw : 1 ≤ leafWeight T (k + 1) := by
      unfold leafWeight leafAddr
      cases hfind : T.leafEntries.find? (fun entry => entry.1 == k + 1) with
      | none => simp [pathWeight]
      | some e =>
        exact Solution.ScaleWeights.pathWeight_pos e.2
          (leafEntries_coords_pos T e (List.mem_of_find?_eq_some hfind))
    have hi : 1 ≤ (alpha0 (2 * scaleS T P k) + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    exact Nat.mul_le_mul hw hi

theorem obs_5_3_scale_floor (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ M →
      5 ≤ scaleI T P ℓ ∧
      4 ≤ leafWeight T ℓ ∧
      25 * leafWeight T ℓ ≤ scaleS T P ℓ ∧
      100 ≤ scaleS T P ℓ ∧
      2 * scaleS T P ℓ ≤ scaleS T P (ℓ - 1) ∧
      200 ≤ scaleS T P (ℓ - 1) := by
  intro ℓ hℓ1 hℓM
  rcases hValid with ⟨hP, ⟨_, _, _, hLeaves, hDepth⟩, hHalf⟩
  have hmemL : ℓ ∈ T.leaves := by
    rw [hLeaves]
    exact List.mem_range'.mpr ⟨ℓ - 1, by omega, by omega⟩
  obtain ⟨⟨s, addr⟩, hentry, hs⟩ := List.mem_map.mp hmemL
  dsimp only at hs; subst s
  have hnd : (T.leafEntries.map Prod.fst).Nodup := by
    change T.leaves.Nodup; rw [hLeaves]; exact List.nodup_range'
  have hfind : leafAddr T ℓ = addr := by
    unfold leafAddr
    rw [find?_fst_eq_of_nodup T.leafEntries hnd hentry]
  have hlen1 : 1 ≤ addr.length := (hDepth (ℓ, addr) hentry).1
  have hw4 : 4 ≤ leafWeight T ℓ := by
    unfold leafWeight
    rw [hfind]
    cases addr with
    | nil => simp at hlen1
    | cons c rest =>
      rw [Solution.ScaleWeights.pathWeight_cons]
      have hcoords := leafEntries_coords_pos T (ℓ, c :: rest) hentry
      have hc1 : 1 ≤ c := hcoords c List.mem_cons_self
      have hrest : 1 ≤ pathWeight rest :=
        Solution.ScaleWeights.pathWeight_pos rest (fun x hx => hcoords x (List.mem_cons_of_mem c hx))
      have h4c : 4 ≤ 4 * c ^ 2 := by nlinarith
      exact Nat.mul_le_mul h4c hrest
  have hhalf_eq : 2 * scaleS T P ℓ ≤ scaleS T P (ℓ - 1) := by
    have h := hHalf ⟨ℓ - 1, by omega⟩
    have hℓ_eq : (ℓ - 1) + 1 = ℓ := by omega
    rwa [hℓ_eq] at h
  have hS_unfold : scaleS T P ℓ = leafWeight T ℓ * (scaleI T P ℓ) ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    simp [scaleS, scaleI]
  have hi2 : 2 ≤ scaleI T P ℓ := by
    unfold scaleI
    have := alpha0_pos (2 * scaleS T P (ℓ - 1))
    omega
  have hS16 : 16 ≤ scaleS T P ℓ := by
    rw [hS_unfold]
    have : 4 ≤ (scaleI T P ℓ) ^ 2 := by nlinarith
    exact le_trans (by norm_num : 16 ≤ 4 * 4) (Nat.mul_le_mul hw4 this)
  have hPrev32 : 32 ≤ scaleS T P (ℓ - 1) := by omega
  have hA0_ge4 : 4 ≤ alpha0 (2 * scaleS T P (ℓ - 1)) := by
    by_contra hlt
    have hle3 : alpha0 (2 * scaleS T P (ℓ - 1)) ≤ 3 := by omega
    have hspec := alpha0_spec_le (2 * scaleS T P (ℓ - 1))
    have hack3 : ackermann (alpha0 (2 * scaleS T P (ℓ - 1))) 1 ≤ ackermann 3 1 :=
      ackermann_row_mono_ge _ 3 1 (by omega) hle3
    have hA3 : ackermann 3 1 = 16 := by decide
    omega
  have hi5 : 5 ≤ scaleI T P ℓ := by unfold scaleI; omega
  have hS25w : 25 * leafWeight T ℓ ≤ scaleS T P ℓ := by
    rw [hS_unfold]
    have hsq : 25 ≤ (scaleI T P ℓ) ^ 2 := by nlinarith
    calc 25 * leafWeight T ℓ = leafWeight T ℓ * 25 := by ring
      _ ≤ leafWeight T ℓ * (scaleI T P ℓ) ^ 2 := Nat.mul_le_mul_left _ hsq
  have hS100 : 100 ≤ scaleS T P ℓ := by omega
  have hPrev200 : 200 ≤ scaleS T P (ℓ - 1) := by omega
  exact ⟨hi5, hw4, hS25w, hS100, hhalf_eq, hPrev200⟩

/-! ## 3. Lemma 5.4: Per-depth internal-node weight sum (`lem:tree-weights`) -/

private theorem internalAddrList_depth_sum_le :
    (∀ (T : ScaleTree) (δ : ℕ),
      ((T.internalAddrList.filter (fun ν => ν.length == δ)).map
        (fun ν => (1 : ℝ) / (pathWeight ν : ℝ))).sum ≤ (1 / 2 : ℝ) ^ δ) ∧
    (∀ (T : ScaleTree) (δ : ℕ), 1 ≤ δ →
      ((T.internalAddrList.filter (fun ν => ν.length == δ)).map
        (fun ν => (1 : ℝ) / (pathWeight ν : ℝ))).sum < (1 / 2 : ℝ) ^ δ) := by
  have hboth : ∀ (δ : ℕ) (T : ScaleTree),
      ((T.internalAddrList.filter (fun ν => ν.length == δ)).map
        (fun ν => (1 : ℝ) / (pathWeight ν : ℝ))).sum ≤ (1 / 2 : ℝ) ^ δ ∧
      (1 ≤ δ →
        ((T.internalAddrList.filter (fun ν => ν.length == δ)).map
          (fun ν => (1 : ℝ) / (pathWeight ν : ℝ))).sum < (1 / 2 : ℝ) ^ δ) := by
    intro δ
    induction δ with
    | zero =>
      intro T
      cases T with
      | leaf _ => simp [ScaleTree.internalAddrList]
      | internal cs =>
        have hzero : ∀ c₀ (xs : List ScaleTree),
            (ScaleTree.internalAddrChildren c₀ xs).filter (fun ν => ν.length == 0) = [] := by
          intro c₀ xs
          induction xs generalizing c₀ with
          | nil => rfl
          | cons ch rs ih =>
            simp only [ScaleTree.internalAddrChildren, List.filter_append, ih (c₀ + 1),
              List.append_nil]
            clear ih
            induction ch.internalAddrList with
            | nil => rfl
            | cons a as iha => simp [iha]
        simp [ScaleTree.internalAddrList, hzero, pathWeight]
    | succ d ihd =>
      intro T
      have hchild : ∀ (c₀ : ℕ) (xs : List ScaleTree),
          ((ScaleTree.internalAddrChildren c₀ xs |>.filter (fun ν => ν.length == d + 1)).map
            (fun ν => (1 : ℝ) / (pathWeight ν : ℝ))).sum ≤
          Solution.ScaleWeights.invSqSum c₀ xs.length * (1 / 2 : ℝ) ^ d := by
        intro c₀ xs
        induction xs generalizing c₀ with
        | nil => simp [ScaleTree.internalAddrChildren, Solution.ScaleWeights.invSqSum]
        | cons ch rs ihr =>
          simp only [ScaleTree.internalAddrChildren, List.filter_append, List.map_append,
            List.sum_append, List.length_cons]
          have hmap_filter :
              (ch.internalAddrList.map (c₀ :: ·)).filter (fun ν => ν.length == d + 1) =
                (ch.internalAddrList.filter (fun ν => ν.length == d)).map (c₀ :: ·) := by
            induction ch.internalAddrList with
            | nil => rfl
            | cons x l ihl =>
              simp only [List.map_cons, List.filter_cons, List.length_cons]
              by_cases hx : x.length = d
              · simp [hx, ihl]
              · have hx1 : (x.length + 1 == d + 1) = false := by
                  simp; omega
                have hx0 : (x.length == d) = false := by
                  simp; omega
                simp [hx1, hx0, ihl]
          rw [hmap_filter, List.map_map]
          have hfactor : ∀ l : List (List ℕ),
              (l.map (fun ν => (1 : ℝ) / (pathWeight (c₀ :: ν) : ℝ))).sum =
                (1 / (4 * (c₀ : ℝ) ^ 2)) * (l.map (fun ν => (1 : ℝ) / (pathWeight ν : ℝ))).sum := by
            intro l
            induction l with
            | nil => simp
            | cons a l ihl =>
              simp only [List.map_cons, List.sum_cons, ihl]
              rw [Solution.ScaleWeights.pathWeight_cons]
              push_cast
              ring
          change ((ch.internalAddrList.filter (fun ν => ν.length == d)).map
            (fun ν => (1 : ℝ) / (pathWeight (c₀ :: ν) : ℝ))).sum + _ ≤ _
          rw [hfactor]
          have hch := (ihd ch).1
          have hc0_nn : (0 : ℝ) ≤ 1 / (4 * (c₀ : ℝ) ^ 2) := by positivity
          have h1 := mul_le_mul_of_nonneg_left hch hc0_nn
          have h2 := ihr (c₀ + 1)
          have hsum_eq : Solution.ScaleWeights.invSqSum c₀ (rs.length + 1) =
              1 / (4 * (c₀ : ℝ) ^ 2) + Solution.ScaleWeights.invSqSum (c₀ + 1) rs.length := by
            exact Solution.ScaleWeights.invSqSum_succ c₀ rs.length
          rw [hsum_eq, add_mul]
          linarith
      cases T with
      | leaf _ =>
        simp only [ScaleTree.internalAddrList, List.filter_nil, List.map_nil, List.sum_nil]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (d + 1) := by positivity
        exact ⟨le_of_lt hpos, fun _ => hpos⟩
      | internal cs =>
        have hdrop : ([] :: ScaleTree.internalAddrChildren 1 cs).filter (fun ν => ν.length == d + 1) =
            (ScaleTree.internalAddrChildren 1 cs).filter (fun ν => ν.length == d + 1) := by
          simp
        simp only [ScaleTree.internalAddrList, hdrop]
        have hlt_half : Solution.ScaleWeights.invSqSum 1 cs.length < 1 / 2 :=
          Solution.ScaleWeights.invSqSum_one_lt_half cs.length
        have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
        have hstrict : Solution.ScaleWeights.invSqSum 1 cs.length * (1 / 2 : ℝ) ^ d <
            (1 / 2 : ℝ) ^ (d + 1) := by
          rw [pow_succ']
          exact mul_lt_mul_of_pos_right hlt_half hpow_pos
        have hle := hchild 1 cs
        exact ⟨le_of_lt (lt_of_le_of_lt hle hstrict), fun _ => lt_of_le_of_lt hle hstrict⟩
  exact ⟨fun T δ => (hboth δ T).1, fun T δ hδ => (hboth δ T).2 hδ⟩

mutual
  private theorem internalAddrList_nodup_aux :
      ∀ (T : ScaleTree), T.internalAddrList.Nodup
    | .leaf _ => by simp [ScaleTree.internalAddrList]
    | .internal cs => by
      simp only [ScaleTree.internalAddrList, List.nodup_cons]
      refine ⟨?_, (internalAddrChildren_nodup_aux 1 cs).1⟩
      intro hmem
      obtain ⟨c, r, heq, _⟩ := (internalAddrChildren_nodup_aux 1 cs).2 [] hmem
      cases heq

  private theorem internalAddrChildren_nodup_aux :
      ∀ (c₀ : ℕ) (cs : List ScaleTree),
        (ScaleTree.internalAddrChildren c₀ cs).Nodup ∧
        ∀ ν ∈ ScaleTree.internalAddrChildren c₀ cs, ∃ c r, ν = c :: r ∧ c₀ ≤ c
    | _, [] => by simp [ScaleTree.internalAddrChildren]
    | c₀, ch :: rs => by
      have ich := internalAddrList_nodup_aux ch
      have irs := internalAddrChildren_nodup_aux (c₀ + 1) rs
      simp only [ScaleTree.internalAddrChildren]
      refine ⟨List.nodup_append.mpr ⟨?_, irs.1, ?_⟩, ?_⟩
      · exact ich.map (fun _ _ h => (List.cons.inj h).2)
      · intro x hx y hy heq
        subst heq
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨c, r', hcr, hge⟩ := irs.2 _ hy
        cases hcr; omega
      · intro ν hν
        rcases List.mem_append.mp hν with h1 | h2
        · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h1
          exact ⟨c₀, r, rfl, le_rfl⟩
        · obtain ⟨c, r, rfl, hge⟩ := irs.2 ν h2
          exact ⟨c, r, rfl, by omega⟩
end

theorem lem_5_4_tree_weights (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) :
    let chain := scaleTreePartitionChain T P M
    (∑ ℓ ∈ Finset.Icc 1 M, (1 : ℝ) / (leafWeight T ℓ : ℝ)) < (1 : ℝ) / 2 ∧
    (∀ δ : ℕ,
      (∑ ν ∈ (internalAddrs T).filter (fun ν => ν.length = δ),
        (1 : ℝ) / (pathWeight ν : ℝ)) ≤ (1 / 2 : ℝ) ^ δ) ∧
    (∀ δ : ℕ, 1 ≤ δ →
      (∑ ν ∈ (internalAddrs T).filter (fun ν => ν.length = δ),
        (1 : ℝ) / (pathWeight ν : ℝ)) < (1 / 2 : ℝ) ^ δ) ∧
    (∑ ν ∈ internalAddrs T, (1 : ℝ) / (pathWeight ν : ℝ)) < 2 ∧
    (sigmaScaleTree T chain : ℝ) < (P : ℝ) / 50 := by
  have hbase := Solution.ScaleWeights.lem_5_1_tree_weights P r M T hValid
  have hsum_eq : ∀ δ : ℕ,
      (∑ ν ∈ (internalAddrs T).filter (fun ν => ν.length = δ),
        (1 : ℝ) / (pathWeight ν : ℝ)) =
      ((T.internalAddrList.filter (fun ν => ν.length == δ)).map
        (fun ν => (1 : ℝ) / (pathWeight ν : ℝ))).sum := by
    intro δ
    have hnd : (T.internalAddrList.filter (fun ν => ν.length == δ)).Nodup :=
      (internalAddrList_nodup_aux T).filter _
    have hset : (internalAddrs T).filter (fun ν => ν.length = δ) =
        (T.internalAddrList.filter (fun ν => ν.length == δ)).toFinset := by
      ext ν
      simp [internalAddrs]
    rw [hset, List.sum_toFinset _ hnd]
  refine ⟨hbase.1, ?_, ?_, hbase.2.1, hbase.2.2⟩
  · intro δ; rw [hsum_eq δ]; exact internalAddrList_depth_sum_le.1 T δ
  · intro δ hδ; rw [hsum_eq δ]; exact internalAddrList_depth_sum_le.2 T δ hδ

/-! ## 4. Fact 5.5: Ultrametric Identity (`fact:ultrametric`) -/

private theorem consecutiveBlocks_disjoint :
    ∀ (xs : List IntervalBlock), (∀ B ∈ xs, B.lo ≤ B.hi) →
      ConsecutiveBlocks xs →
      ∀ B₁ ∈ xs, ∀ B₂ ∈ xs, ∀ u : ℕ,
        B₁.lo ≤ u → u ≤ B₁.hi → B₂.lo ≤ u → u ≤ B₂.hi → B₁ = B₂ := by
  intro xs
  induction xs with
  | nil => intro _ _ B₁ hB₁; cases hB₁
  | cons A rest ih =>
    have hhead_lt : ∀ (ys : List IntervalBlock) (B : IntervalBlock),
        ConsecutiveBlocks (B :: ys) → (∀ C ∈ B :: ys, C.lo ≤ C.hi) →
        ∀ C ∈ ys, B.hi < C.lo := by
      intro ys
      induction ys with
      | nil => intro _ _ _ _ hC; cases hC
      | cons Y zs ihy =>
        intro B hcon hle C hC
        obtain ⟨hadj, hcon'⟩ := hcon
        rcases List.mem_cons.mp hC with rfl | hCz
        · omega
        · have hYle : Y.lo ≤ Y.hi := hle Y (List.mem_cons_of_mem B List.mem_cons_self)
          have hrest : ∀ D ∈ Y :: zs, D.lo ≤ D.hi := fun D hD => hle D (List.mem_cons_of_mem B hD)
          have hYC := ihy Y hcon' hrest C hCz
          omega
    intro hpos hcon B₁ hB₁ B₂ hB₂ u h1l h1h h2l h2h
    rcases List.mem_cons.mp hB₁ with rfl | h1r <;> rcases List.mem_cons.mp hB₂ with rfl | h2r
    · rfl
    · have hlt := hhead_lt rest B₁ hcon hpos B₂ h2r; omega
    · have hlt := hhead_lt rest B₂ hcon hpos B₁ h1r; omega
    · have hcon' : ConsecutiveBlocks rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hcon.2
      exact ih (fun C hC => hpos C (List.mem_cons_of_mem A hC)) hcon' B₁ h1r B₂ h2r u h1l h1h h2l h2h

private theorem consecutiveBlocks_cover :
    ∀ (N : ℕ) (blocks : List IntervalBlock),
      IsContiguousBlockPartition N blocks →
      ∀ u : ℕ, 1 ≤ u → u ≤ N →
        ∃ B ∈ blocks, B.lo ≤ u ∧ u ≤ B.hi := by
  intro N blocks hPart u hu1 huN
  rcases hPart with ⟨hbnds, hcon, hends⟩
  cases blocks with
  | nil =>
    simp at hends; omega
  | cons A rest =>
    have hlast : ∀ (C : IntervalBlock) (ys : List IntervalBlock),
        ConsecutiveBlocks (C :: ys) →
        (∀ B ∈ C :: ys, B.lo ≤ B.hi) →
        ∀ last : IntervalBlock, (C :: ys).getLast? = some last →
        ∀ x : ℕ, C.lo ≤ x → x ≤ last.hi → ∃ B ∈ C :: ys, B.lo ≤ x ∧ x ≤ B.hi := by
      intro C ys
      induction ys generalizing C with
      | nil =>
        intro _ _ last hlast x hxl hxh
        simp at hlast; subst hlast
        exact ⟨C, List.mem_cons_self, hxl, hxh⟩
      | cons Y zs ih =>
        intro hcon' hle' last hlast x hxl hxh
        by_cases hxC : x ≤ C.hi
        · exact ⟨C, List.mem_cons_self, hxl, hxC⟩
        · have hadj : C.hi + 1 = Y.lo := hcon'.1
          have hlast' : (Y :: zs).getLast? = some last := by
            simpa using hlast
          obtain ⟨B, hB, hlo, hhi⟩ := ih Y hcon'.2
            (fun D hD => hle' D (List.mem_cons_of_mem C hD)) last hlast' x (by omega) hxh
          exact ⟨B, List.mem_cons_of_mem C hB, hlo, hhi⟩
    cases hgl : (A :: rest).getLast? with
    | none => simp at hgl
    | some last =>
      rw [hgl] at hends
      simp only [List.head?_cons] at hends
      obtain ⟨hAlo, hlahi⟩ := hends
      exact hlast A rest hcon (fun B hB => (hbnds B hB).2.1) last hgl u (by omega) (by omega)

private theorem blockAt_mem_and_contains {N : ℕ} {blocks : List IntervalBlock}
    (hPart : IsContiguousBlockPartition N blocks) {u : ℕ} (hu1 : 1 ≤ u) (huN : u ≤ N) :
    blockAt blocks u ∈ blocks ∧ (blockAt blocks u).lo ≤ u ∧ u ≤ (blockAt blocks u).hi := by
  obtain ⟨B, hB, hlo, hhi⟩ := consecutiveBlocks_cover N blocks hPart u hu1 huN
  have hsome : ∃ B', blocks.find? (fun C => decide (C.lo ≤ u ∧ u ≤ C.hi)) = some B' := by
    rcases h : blocks.find? (fun C => decide (C.lo ≤ u ∧ u ≤ C.hi)) with _ | B'
    · exfalso
      have hbad := List.find?_eq_none.mp h B hB
      simp [hlo, hhi] at hbad
    · exact ⟨B', h⟩
  obtain ⟨B', hfind⟩ := hsome
  unfold blockAt
  change (blocks.find? (fun C => decide (C.lo ≤ u ∧ u ≤ C.hi))).getD ⟨0, 0⟩ ∈ blocks ∧ _
  rw [hfind]
  have hmem' := List.mem_of_find?_eq_some hfind
  have hp' := List.find?_some hfind
  simp only [decide_eq_true_eq] at hp'
  exact ⟨hmem', hp'.1, hp'.2⟩

private theorem blockAt_eq_of_mem_contains {N : ℕ} {blocks : List IntervalBlock}
    (hPart : IsContiguousBlockPartition N blocks) {B : IntervalBlock} (hB : B ∈ blocks)
    {u : ℕ} (hu1 : 1 ≤ u) (huN : u ≤ N) (hlo : B.lo ≤ u) (hhi : u ≤ B.hi) :
    blockAt blocks u = B := by
  have ⟨hmem, hlo', hhi'⟩ := blockAt_mem_and_contains hPart hu1 huN
  exact consecutiveBlocks_disjoint blocks (fun C hC => (hPart.1 C hC).2.1) hPart.2.1
    _ hmem B hB u hlo' hhi' hlo hhi

private theorem find?_or_val {M : ℕ} (p q : Fin M → Bool) (xs : List (Fin M))
    (hsorted : xs.Pairwise (fun i j => i.val < j.val)) :
    (match xs.find? (fun i => p i || q i) with | some i => i.val + 1 | none => M + 1) =
    min
      (match xs.find? p with | some i => i.val + 1 | none => M + 1)
      (match xs.find? q with | some i => i.val + 1 | none => M + 1) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have hsorted' := (List.pairwise_cons.mp hsorted).2
    have hlt_all : ∀ b ∈ rest, a.val < b.val := (List.pairwise_cons.mp hsorted).1
    have hle_match : ∀ (r : Fin M → Bool),
        a.val + 1 ≤ match rest.find? r with | some i => i.val + 1 | none => M + 1 := by
      intro r
      cases h : rest.find? r with
      | none => exact Nat.succ_le_succ (le_of_lt a.isLt)
      | some i => exact Nat.succ_le_succ (le_of_lt (hlt_all i (List.mem_of_find?_eq_some h)))
    simp only [List.find?_cons]
    cases hp : p a <;> cases hq : q a
    · simp only [Bool.false_or]
      exact ih hsorted'
    · simp only [Bool.false_or]
      symm; exact min_eq_right (hle_match p)
    · simp only [Bool.true_or]
      symm; exact min_eq_left (hle_match q)
    · simp only [Bool.true_or, min_self]

theorem fact_5_5_ultrametric {M : ℕ} (P : ℕ)
    (chain : Fin (M + 1) → List IntervalBlock)
    (hChain : IsNestedPartitionChain P chain)
    (a b c : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ P) :
    partSepScale P chain a c =
      min (partSepScale P chain a b) (partSepScale P chain b c) := by
  have hb1 : 1 ≤ b := by omega
  have haP : a ≤ P := by omega
  have hbP : b ≤ P := by omega
  have hc1 : 1 ≤ c := by omega
  have hguard_ac : ¬ (P < a ∨ P < c ∨ a = 0 ∨ c = 0) := by omega
  have hguard_ab : ¬ (P < a ∨ P < b ∨ a = 0 ∨ b = 0) := by omega
  have hguard_bc : ¬ (P < b ∨ P < c ∨ b = 0 ∨ c = 0) := by omega
  simp only [partSepScale, hguard_ac, hguard_ab, hguard_bc, ↓reduceIte]
  have hpred : ∀ ℓ : Fin M,
      decide (blockAt (chain ℓ.succ) a ≠ blockAt (chain ℓ.succ) c) =
        (decide (blockAt (chain ℓ.succ) a ≠ blockAt (chain ℓ.succ) b) ||
         decide (blockAt (chain ℓ.succ) b ≠ blockAt (chain ℓ.succ) c)) := by
    intro ℓ
    have hPart := hChain.2.2.1 ℓ.succ
    by_cases heq : blockAt (chain ℓ.succ) a = blockAt (chain ℓ.succ) c
    · have ⟨hmemA, hAlo, _⟩ := blockAt_mem_and_contains hPart ha haP
      have ⟨_, _, hChi⟩ := blockAt_mem_and_contains hPart hc1 hc
      rw [← heq] at hChi
      have hba : blockAt (chain ℓ.succ) b = blockAt (chain ℓ.succ) a :=
        blockAt_eq_of_mem_contains hPart hmemA hb1 hbP (by omega) (by omega)
      simp [heq, hba]
    · by_cases hab' : blockAt (chain ℓ.succ) a = blockAt (chain ℓ.succ) b
      · have hbc' : blockAt (chain ℓ.succ) b ≠ blockAt (chain ℓ.succ) c := by
          intro h; exact heq (hab'.trans h)
        simp [hab', hbc']
      · simp [heq, hab']
  have hcongr : (List.finRange M).find? (fun ℓ : Fin M =>
      decide (blockAt (chain ℓ.succ) a ≠ blockAt (chain ℓ.succ) c)) =
    (List.finRange M).find? (fun ℓ : Fin M =>
      decide (blockAt (chain ℓ.succ) a ≠ blockAt (chain ℓ.succ) b) ||
      decide (blockAt (chain ℓ.succ) b ≠ blockAt (chain ℓ.succ) c)) := by
    congr 1; funext ℓ; exact hpred ℓ
  rw [hcongr]
  have hpw : (List.finRange M).Pairwise (fun i j : Fin M => i.val < j.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [List.getElem_finRange, hij]
  exact find?_or_val
    (fun ℓ => decide (blockAt (chain ℓ.succ) a ≠ blockAt (chain ℓ.succ) b))
    (fun ℓ => decide (blockAt (chain ℓ.succ) b ≠ blockAt (chain ℓ.succ) c))
    (List.finRange M) hpw

/-! ## 5. Theorem 3.2 with explicit `C_red = 11` (`thm:mod1-reduction`) -/

theorem thm_3_2_mod1_reduction_11 :
    ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes = n →
      ValidDequeSeq init.tree ops →
      ∃ (HL : FoldedPopProcess (popCount ops)) (HR : FoldedPopProcess (ejectCount ops)),
        dequeSequenceCost init.tree ops ≤
          2 * (HL.J : ℝ) + 2 * (HR.J : ℝ) + 11 * ((n : ℝ) + (m : ℝ)) := by
  intro α _ n m init ops hn hValid
  let h_2_3 := @Solution.BSTProjections.lem_3_1_bst_projection
  let h_2_4 := @Solution.BSTProjections.lem_3_2_cascade_equiv
  let h_3_3 := @Solution.KeyAssignmentSpine.lem_3_3_nested_keys
  let h_3_4 := fun {β : Type} [LinearOrder β] =>
    Solution.KeyAssignmentSpine.lem_3_4_spine_accounting h_2_3 h_2_4 (α := β)
  have h_emp := Solution.EmptyingMod1.lem_3_5_emptying_sim h_2_4
  obtain ⟨asn, _⟩ := h_3_3 init ops hValid
  have hCost := (h_3_4 n m init ops hn hValid asn).1
  have hHL_ex : ∃ HL : FoldedPopProcess (popCount ops),
      (asn.cPopU : ℝ) ≤ (popCount ops : ℝ) + (HL.J : ℝ) := by
    by_cases hdL : popCount ops = 0
    · obtain ⟨proc0, hJ0⟩ := Solution.EmptyingMod1.EmptyingSimInternal.exists_foldedPopProcess_of_eq_zero hdL
      have hcPop0 : asn.cPopU = 0 := by
        unfold ThreeWayKeyAssignment.cPopU
        apply Finset.sum_eq_zero
        intro i _
        rcases hp : (asn.opsR i).isPop with _ | _
        · rfl
        · exfalso
          have hkind := asn.hKind i
          have hp_orig : (ops i).isPop = true := by
            rcases h1 : ops i with _ | _ | _ | _ <;>
              rcases h2 : asn.opsR i with _ | _ | _ | _ <;>
              · rw [h1, h2] at hkind; rw [h2] at hp; cases hkind
                try rfl
                try cases hp
          have hpos : 0 < popCount ops :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp_orig⟩⟩
          omega
      refine ⟨proc0, ?_⟩
      rw [hcPop0, hJ0, hdL]; norm_num
    · have hdL1 : 1 ≤ popCount ops := by omega
      obtain ⟨execL, heqL, _, _⟩ := h_emp.2.1 init ops asn hValid hdL1
      obtain ⟨_, procL, _, _, hleL⟩ := h_emp.2.2.2 (popCount ops) hdL1 execL
      refine ⟨procL, ?_⟩
      rw [← heqL]; exact_mod_cast hleL
  have hHR_ex : ∃ HR : FoldedPopProcess (ejectCount ops),
      (asn.cEjectW : ℝ) ≤ (ejectCount ops : ℝ) + (HR.J : ℝ) := by
    by_cases hdR : ejectCount ops = 0
    · obtain ⟨proc0, hJ0⟩ := Solution.EmptyingMod1.EmptyingSimInternal.exists_foldedPopProcess_of_eq_zero hdR
      have hcEj0 : asn.cEjectW = 0 := by
        unfold ThreeWayKeyAssignment.cEjectW
        apply Finset.sum_eq_zero
        intro i _
        rcases he : (asn.opsR i).isEject with _ | _
        · rfl
        · exfalso
          have hkind := asn.hKind i
          have he_orig : (ops i).isEject = true := by
            rcases h1 : ops i with _ | _ | _ | _ <;>
              rcases h2 : asn.opsR i with _ | _ | _ | _ <;>
              · rw [h1, h2] at hkind; rw [h2] at he; cases hkind
                try rfl
                try cases he
          have hpos : 0 < ejectCount ops :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, he_orig⟩⟩
          omega
      refine ⟨proc0, ?_⟩
      rw [hcEj0, hJ0, hdR]; norm_num
    · have hdR1 : 1 ≤ ejectCount ops := by omega
      obtain ⟨execR, heqR⟩ :=
        Solution.EmptyingMod1.EmptyingSimInternal.mirror_eject_to_oneSided h_emp.2.1 init ops asn hValid hdR1
      obtain ⟨_, procR, _, _, hleR⟩ := h_emp.2.2.2 (ejectCount ops) hdR1 execR
      refine ⟨procR, ?_⟩
      rw [← heqR]; exact_mod_cast hleR
  obtain ⟨HL, hHL⟩ := hHL_ex
  obtain ⟨HR, hHR⟩ := hHR_ex
  have hd_le : (popCount ops : ℝ) + (ejectCount ops : ℝ) ≤ (m : ℝ) := by
    have : popCount ops + ejectCount ops ≤ m := by
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin m => (ops i).isPop)
          (Finset.univ.filter fun i : Fin m => (ops i).isEject) := by
        rw [Finset.disjoint_filter]
        intro i _ hp he
        cases h : ops i <;> simp [h, DequeOp.isPop, DequeOp.isEject] at hp he
      calc popCount ops + ejectCount ops
          = ((Finset.univ.filter fun i : Fin m => (ops i).isPop) ∪
             (Finset.univ.filter fun i : Fin m => (ops i).isEject)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := Fintype.card_fin m
    exact_mod_cast this
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨HL, HR, by linarith⟩

/-! ## 6. Observation 6.2 & Theorem 6.1 (explicit `C₀ = 6`) -/

private theorem buildScaleBaseLoop_leaf_depth (W c S_curr M_curr : ℕ) (acc : List ScaleTree)
    (hacc : ∀ t ∈ acc, ∃ s : ℕ, t = ScaleTree.leaf s) :
    ∀ T S_out M_out,
      buildScaleBaseLoop W c S_curr M_curr acc = (some T, S_out, M_out) →
      ∀ e ∈ T.leafEntries, e.2.length = 1 := by
  induction S_curr using Nat.strongRecOn generalizing c M_curr acc with
  | ind S_curr ih =>
    intro T S_out M_out hres
    unfold buildScaleBaseLoop at hres
    dsimp only at hres
    split_ifs at hres with h
    · have hlt : (4 * c ^ 2 * W * (alpha0 (2 * S_curr) + 1) ^ 2) < S_curr := by omega
      have hacc' : ∀ t ∈ acc ++ [ScaleTree.leaf (M_curr + 1)],
          ∃ s : ℕ, t = ScaleTree.leaf s := by
        intro t ht
        rcases List.mem_append.mp ht with ht1 | ht2
        · exact hacc t ht1
        · simp at ht2; exact ⟨M_curr + 1, ht2⟩
      exact ih _ hlt (c + 1) (M_curr + 1) _ hacc' T S_out M_out hres
    · cases acc with
      | nil => simp at hres
      | cons a rest =>
        simp only [Prod.mk.injEq, Option.some.injEq] at hres
        obtain ⟨rfl, _, _⟩ := hres
        intro e he
        have hlen : ∀ (c₀ : ℕ) (xs : List ScaleTree),
            (∀ t ∈ xs, ∃ s : ℕ, t = ScaleTree.leaf s) →
            ∀ e ∈ ScaleTree.leafEntriesChildren c₀ xs, e.2.length = 1 := by
          intro c₀ xs hxs e' he'
          induction xs generalizing c₀ with
          | nil => simp [ScaleTree.leafEntriesChildren] at he'
          | cons ch rs ihr =>
            simp only [ScaleTree.leafEntriesChildren, List.mem_append, List.mem_map] at he'
            rcases he' with ⟨⟨s, ad⟩, hm, rfl⟩ | htl
            · obtain ⟨s', rfl⟩ := hxs ch List.mem_cons_self
              simp [ScaleTree.leafEntries] at hm
              rcases hm with ⟨_, rfl⟩
              rfl
            · exact ihr (c₀ + 1) (fun t ht => hxs t (List.mem_cons_of_mem ch ht)) htl
        exact hlen 1 (a :: rest) hacc e he

private theorem buildScaleInternalLoop_leaf_depth
    (q : ℕ) (rec_ : ℕ → ℕ → ℕ → Option ScaleTree × ℕ × ℕ)
    (hrec : ∀ W S M T S' M', rec_ W S M = (some T, S', M') →
      ∀ e ∈ T.leafEntries, e.2.length = q)
    (W S_curr M_curr : ℕ) (acc : List ScaleTree) (cs : List ℕ)
    (hacc : ∀ ch ∈ acc, ∀ e ∈ ch.leafEntries, e.2.length = q) :
    ∀ T S_out M_out,
      buildScaleInternalLoop rec_ W S_curr M_curr acc cs = (some T, S_out, M_out) →
      ∀ e ∈ T.leafEntries, e.2.length = q + 1 := by
  have hchildren : ∀ (c₀ : ℕ) (xs : List ScaleTree),
      (∀ ch ∈ xs, ∀ e ∈ ch.leafEntries, e.2.length = q) →
      ∀ e ∈ ScaleTree.leafEntriesChildren c₀ xs, e.2.length = q + 1 := by
    intro c₀ xs hxs e he
    induction xs generalizing c₀ with
    | nil => simp [ScaleTree.leafEntriesChildren] at he
    | cons ch rs ihr =>
      simp only [ScaleTree.leafEntriesChildren, List.mem_append, List.mem_map] at he
      rcases he with ⟨⟨s, ad⟩, hm, rfl⟩ | htl
      · simp only [List.length_cons]
        exact congrArg (· + 1) (hxs ch List.mem_cons_self ⟨s, ad⟩ hm)
      · exact ihr (c₀ + 1) (fun t ht => hxs t (List.mem_cons_of_mem ch ht)) htl
  induction cs generalizing S_curr M_curr acc with
  | nil =>
    intro T S_out M_out hres
    simp only [buildScaleInternalLoop] at hres
    cases acc with
    | nil => simp at hres
    | cons a rest =>
      simp only [Prod.mk.injEq, Option.some.injEq] at hres
      obtain ⟨rfl, _, _⟩ := hres
      exact hchildren 1 (a :: rest) hacc
  | cons c rest ih =>
    intro T S_out M_out hres
    simp only [buildScaleInternalLoop] at hres
    rcases hc : rec_ (4 * c ^ 2 * W) S_curr M_curr with ⟨child?, S_next, M_next⟩
    rw [hc] at hres
    cases child? with
    | none =>
      cases acc with
      | nil => simp at hres
      | cons a rest' =>
        simp only [Prod.mk.injEq, Option.some.injEq] at hres
        obtain ⟨rfl, _, _⟩ := hres
        exact hchildren 1 (a :: rest') hacc
    | some ch =>
      have hch : ∀ e ∈ ch.leafEntries, e.2.length = q := hrec _ _ _ ch S_next M_next hc
      have hacc' : ∀ t ∈ acc ++ [ch], ∀ e ∈ t.leafEntries, e.2.length = q := by
        intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · exact hacc t h1
        · simp at h2; subst h2; exact hch
      exact ih S_next M_next (acc ++ [ch]) hacc' T S_out M_out hres

private theorem buildScaleTreeAtQ_leaf_depth :
    ∀ (q W S_in M_in : ℕ) (T : ScaleTree) (S_out M_out : ℕ),
      buildScaleTreeAtQ q W S_in M_in = (some T, S_out, M_out) →
      ∀ e ∈ T.leafEntries, e.2.length = q := by
  intro q
  induction q with
  | zero =>
    intro W S_in M_in T S_out M_out h; simp [buildScaleTreeAtQ] at h
  | succ q ih =>
    cases q with
    | zero =>
      intro W S_in M_in T S_out M_out h
      exact buildScaleBaseLoop_leaf_depth W 1 S_in M_in [] (by simp) T S_out M_out h
    | succ q' =>
      intro W S_in M_in T S_out M_out h
      exact buildScaleInternalLoop_leaf_depth (q' + 1) (buildScaleTreeAtQ (q' + 1))
        (ih · · · · · ·) W S_in M_in [] _ (by simp) T S_out M_out h

private theorem scaleTree_pow_mul_le (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) :
    ∀ k : ℕ, k ≤ M → 2 ^ k * scaleS T P k ≤ P := by
  intro k hk
  induction k with
  | zero => simp [scaleS]
  | succ k ih =>
    have hstep := hValid.2.2 ⟨k, hk⟩
    have hprev := ih (by omega)
    calc 2 ^ (k + 1) * scaleS T P (k + 1)
        = 2 ^ k * (2 * scaleS T P (k + 1)) := by ring
      _ ≤ 2 ^ k * scaleS T P k := Nat.mul_le_mul_left _ hstep
      _ ≤ P := hprev

theorem obs_6_2_build_valid (r P : ℕ) (hr : 1 ≤ r) (hP : 1 ≤ P) :
    match buildScaleTreeRoot r P with
    | (none, S_out, M) =>
      M = 0 ∧ S_out = P ∧ (buildScaleTree r 0 1 P).1 = none
    | (some T, S_out, M) =>
      1 ≤ M ∧ M ≤ Nat.log 2 P ∧
      ValidScaleTree P r M T ∧
      scaleS T P M = S_out ∧
      S_out = (buildScaleTree r 0 1 P).2 ∧
      (∀ entry ∈ T.leafEntries, entry.2.length = r) ∧
      (∀ ℓ ∈ Finset.Icc 1 M,
        16 ≤ scaleS T P ℓ ∧ 2 * scaleS T P ℓ ≤ scaleS T P (ℓ - 1)) := by
  have h61 := Solution.Contraction.lem_6_1_build_scale_tree_of_deps
    Solution.Ackermann.lem_A_1_ack_basic r P hr hP
  have hroot := h61.2.2
  rcases hres : buildScaleTreeRoot r P with ⟨τ?, S_out, M⟩
  rw [hres] at hroot
  cases τ? with
  | none => exact hroot
  | some T =>
    obtain ⟨hM1, hValid, hSM, hSout⟩ := hroot
    have hdepth : ∀ entry ∈ T.leafEntries, entry.2.length = r := by
      have hcall : buildScaleTreeAtQ r 1 P 0 = (some T, S_out, M) := by
        have hr0 : 0 < r := by omega
        simpa [buildScaleTreeRoot, buildScaleTreeCall, hr0] using hres
      exact buildScaleTreeAtQ_leaf_depth r 1 P 0 T S_out M hcall
    have hMlog : M ≤ Nat.log 2 P := by
      have hpow := scaleTree_pow_mul_le P r M T hValid M le_rfl
      have hpos : 1 ≤ scaleS T P M := scaleS_pos_of_pos T P hP M
      have h2le : 2 ^ M ≤ P := by
        calc 2 ^ M = 2 ^ M * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ M * scaleS T P M := Nat.mul_le_mul_left _ hpos
          _ ≤ P := hpow
      exact Nat.le_log_of_pow_le (by norm_num) h2le
    have hfloors : ∀ ℓ ∈ Finset.Icc 1 M,
        16 ≤ scaleS T P ℓ ∧ 2 * scaleS T P ℓ ≤ scaleS T P (ℓ - 1) := by
      intro ℓ hℓ
      have hmem := Finset.mem_Icc.mp hℓ
      have hfl := obs_5_3_scale_floor P r M T hValid ℓ hmem.1 hmem.2
      exact ⟨by omega, hfl.2.2.2.2.1⟩
    exact ⟨hM1, hMlog, hValid, hSM, hSout, hdepth, hfloors⟩

private theorem leaf_sizes_lt_two_scaleS (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) :
    ∀ Q ∈ scaleTreePartitionChain T P M (Fin.last M), Q.size < 2 * scaleS T P M := by
  intro Q hQ
  have hChain : ∀ ℓ : ℕ, ℓ ≤ M →
      ∀ X ∈ scaleTreePartitionLevel T P ℓ,
        1 ≤ X.lo ∧ scaleS T P ℓ ≤ X.size ∧ (ℓ = 0 ∨ X.size < 2 * scaleS T P ℓ) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _ X hX
      have hPne : P ≠ 0 := by have := hValid.1; omega
      simp only [scaleTreePartitionLevel, hPne, ↓reduceIte, List.mem_singleton] at hX
      subst hX
      exact ⟨le_rfl, by simp [IntervalBlock.size, scaleS, hValid.1], Or.inl rfl⟩
    | succ k ih =>
      intro hk X hX
      simp only [scaleTreePartitionLevel, List.mem_flatMap] at hX
      obtain ⟨Y, hY, hXY⟩ := hX
      have ⟨hYlo, hYsz, _⟩ := ih (by omega) Y hY
      set S := scaleS T P (k + 1)
      have hSpos : 1 ≤ S := scaleS_pos_of_pos T P hValid.1 (k + 1)
      have h2S : 2 * S ≤ Y.size := le_trans (hValid.2.2 ⟨k, hk⟩) hYsz
      have hY_le : Y.lo ≤ Y.hi := by
        by_contra hlt
        simp [IntervalBlock.size, show ¬ (Y.lo ≤ Y.hi) by omega] at h2S
        omega
      have hYsz_eq : Y.size = Y.hi - Y.lo + 1 := by simp [IntervalBlock.size, hY_le]
      have hnot : ¬ (S = 0 ∨ Y.size < 2 * S) := by omega
      simp only [splitIntervalBySize, hnot, ↓reduceIte, List.mem_map, List.mem_range] at hXY
      obtain ⟨idx, hidx, rfl⟩ := hXY
      set K := Y.size / S
      have hK_ge : 2 ≤ K := Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa [mul_comm] using h2S)
      have hKS_le : K * S ≤ Y.size := Nat.div_mul_le_self Y.size S
      have hlt_rem : Y.size < (K + 1) * S := by
        have := Nat.lt_mul_div_succ Y.size (show 0 < S by omega)
        calc Y.size < S * (K + 1) := this
          _ = (K + 1) * S := by ring
      by_cases hlast : idx + 1 < K
      · simp only [hlast, ↓reduceIte]
        have hlo_le : Y.lo + idx * S ≤ Y.lo + (idx + 1) * S - 1 := by
          have : idx * S + S = (idx + 1) * S := by ring
          omega
        refine ⟨by omega, ?_, Or.inr ?_⟩
        · simp only [IntervalBlock.size, hlo_le, ↓reduceIte]
          have : idx * S + S = (idx + 1) * S := by ring
          omega
        · simp only [IntervalBlock.size, hlo_le, ↓reduceIte]
          have : idx * S + S = (idx + 1) * S := by ring
          omega
      · simp only [hlast, ↓reduceIte]
        have hidx_eq : idx = K - 1 := by omega
        subst hidx_eq
        have h1 : (K - 1) * S + S = K * S := by
          calc (K - 1) * S + S = (K - 1 + 1) * S := by ring
            _ = K * S := by rw [show K - 1 + 1 = K by omega]
        have h2 : K * S + S = (K + 1) * S := by ring
        have hlo_le : Y.lo + (K - 1) * S ≤ Y.hi := by omega
        refine ⟨by omega, ?_, Or.inr ?_⟩
        · simp only [IntervalBlock.size, hlo_le, ↓reduceIte]; omega
        · simp only [IntervalBlock.size, hlo_le, ↓reduceIte]; omega
  have hM1 : 1 ≤ M := hValid.2.1.2.1
  rcases (hChain M le_rfl Q hQ).2.2 with h0 | hlt
  · omega
  · exact hlt

private theorem w_lt_pow6_of_empty (B w : ℕ) (hB : 2 ^ 36 ≤ B)
    (hbd : w < 16 * B * (alpha0 w + 1) ^ 2) : False ∨ w < B ^ 6 := by
  right
  by_cases hw : w < 2 ^ 216
  · have : 2 ^ 216 = (2 ^ 36) ^ 6 := by norm_num
    exact lt_of_lt_of_le hw (by rw [this]; exact Nat.pow_le_pow_left hB 6)
  · have hwge : 2 ^ 216 ≤ w := by omega
    have hlog := (Solution.Ackermann.lem_A_1_ack_basic.1.2.2.2.2.2.2.1 w (by omega)).1
    -- Actually easier: use `alpha0 w ≤ Nat.clog 2 w` and prove `(Nat.clog 2 w + 1)^12 < w`?
    -- Wait: `(2^36)^6` vs `w`: `(alpha0 w + 1)^2 < w^(1/6)` => `(alpha0 w + 1)^12 < w`.
    have hc_le : 216 ≤ Nat.clog 2 w := by
      have : 216 = Nat.clog 2 (2 ^ 216) := by
        rw [Nat.clog_pow 2 216 (by norm_num)]
      rw [this]; exact Nat.clog_mono_right 2 hwge
    have hpow_w : 2 ^ (Nat.clog 2 w - 1) < w := by
      have hcpos : 0 < Nat.clog 2 w := by omega
      exact Nat.lt_of_not_le fun hle => by
        have hle2 := Nat.clog_mono_right 2 hle
        rw [Nat.clog_pow 2 (Nat.clog 2 w - 1) (by norm_num)] at hle2
        omega
    have h_aux : ∀ z : ℕ, 216 ≤ z → (z + 1) ^ 12 ≤ 2 ^ (z - 1) := by
      intro z hz
      induction z, hz using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk1 : (k + 2) ^ 12 ≤ 2 * (k + 1) ^ 12 := by
          have : (k + 2) ≤ (k + 1) + 1 := le_rfl
          -- `(k+2)^12 / (k+1)^12 = (1 + 1/(k+1))^12 ≤ (218/217)^12 < 2`
          have hreal : ((k + 2 : ℝ) / (k + 1 : ℝ)) ^ 12 ≤ 2 := by
            have hkpos : (0 : ℝ) < k + 1 := by positivity
            have hfrac : (k + 2 : ℝ) / (k + 1 : ℝ) ≤ (218 : ℝ) / 217 := by
              rw [div_le_div_iff₀ hkpos (by norm_num)]
              have : (216 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              linarith
            calc ((k + 2 : ℝ) / (k + 1 : ℝ)) ^ 12
                ≤ ((218 : ℝ) / 217) ^ 12 := by gcongr
              _ ≤ 2 := by norm_num
          have hkpos : (0 : ℝ) < (k + 1 : ℝ) ^ 12 := by positivity
          have hr' : ((k + 2 : ℝ) ^ 12) ≤ 2 * ((k + 1 : ℝ) ^ 12) := by
            rw [div_pow, div_le_iff₀ hkpos] at hreal
            linarith
          exact_mod_cast hr'
        have hpow2 : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
          have : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [this, pow_succ']
        rw [hpow2]
        exact le_trans hk1 (Nat.mul_le_mul_left 2 ih)
    have ha12 : (alpha0 w + 1) ^ 12 < w := by
      have ha_le : alpha0 w + 1 ≤ Nat.clog 2 w + 1 := Nat.add_le_add_right hlog 1
      exact lt_of_le_of_lt (Nat.pow_le_pow_left ha_le 12)
        (lt_of_le_of_lt (h_aux (Nat.clog 2 w) hc_le) hpow_w)
    have h6 : w ^ 6 < (16 * B) ^ 6 * ((alpha0 w + 1) ^ 2) ^ 6 := by
      rw [← mul_pow]
      exact Nat.pow_lt_pow_left (by simpa [mul_assoc] using hbd) (by norm_num)
    have h6' : ((alpha0 w + 1) ^ 2) ^ 6 < w := by
      rwa [← pow_mul]
    have h6'' : (16 * B) ^ 6 * ((alpha0 w + 1) ^ 2) ^ 6 < (16 * B) ^ 6 * w :=
      Nat.mul_lt_mul_of_pos_left h6' (by positivity)
    have hw5 : w ^ 5 < (16 * B) ^ 6 := by
      have htot : w ^ 5 * w < (16 * B) ^ 6 * w := by
        calc w ^ 5 * w = w ^ 6 := by ring
          _ < (16 * B) ^ 6 * ((alpha0 w + 1) ^ 2) ^ 6 := h6
          _ < (16 * B) ^ 6 * w := h6''
      exact Nat.lt_of_mul_lt_mul_right htot
    have h16B : (16 * B) ^ 6 ≤ (B ^ 6) ^ 5 := by
      have h16 : 16 ^ 6 ≤ B ^ 24 := by
        have h16_le_B : 16 ≤ B := le_trans (by decide : 16 ≤ 2 ^ 36) hB
        have hB1 : 1 ≤ B := by omega
        exact le_trans (Nat.pow_le_pow_left h16_le_B 6)
          (Nat.pow_le_pow_right hB1 (by omega : 6 ≤ 24))
      calc (16 * B) ^ 6 = 16 ^ 6 * B ^ 6 := by ring
        _ ≤ B ^ 24 * B ^ 6 := Nat.mul_le_mul_right _ h16
        _ = (B ^ 6) ^ 5 := by ring
    exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) (lt_of_lt_of_le hw5 h16B)

theorem thm_6_1_mod4_contraction_v3 :
    ∀ P r : ℕ, 1 ≤ P → 1 ≤ r →
      let bound := (max (alphaHierarchy r P) (2 ^ (36 ^ r))) ^ (6 ^ r)
      (2 * P < bound ∨
        ∃ (M : ℕ) (T : ScaleTree), ValidScaleTree P r M T ∧
          2 * scaleS T P M ≤ bound ∧
          ∀ Q ∈ scaleTreePartitionChain T P M (Fin.last M), Q.size < bound) ∧
      (r = alphaOmega P →
        P < 2 ^ (216 ^ r) ∨
        ∃ (M : ℕ) (T : ScaleTree), ValidScaleTree P r M T ∧
          ∀ Q ∈ scaleTreePartitionChain T P M (Fin.last M), Q.size < 2 ^ (216 ^ r)) ∧
      (r = 1 →
        2 * P < (max (alphaHierarchy 1 P) (2 ^ 36)) ^ 6 ∨
        ∃ (M : ℕ) (T : ScaleTree), ValidScaleTree P 1 M T ∧
          ∀ Q ∈ scaleTreePartitionChain T P M (Fin.last M),
            Q.size < (max (alphaHierarchy 1 P) (2 ^ 36)) ^ 6) := by
  intro P r hP hr
  have h61 := Solution.Contraction.lem_6_1_build_scale_tree_of_deps
    Solution.Ackermann.lem_A_1_ack_basic r P hr hP
  let bound := (max (alphaHierarchy r P) (2 ^ (36 ^ r))) ^ (6 ^ r)
  have hmain : 2 * P < bound ∨
      ∃ (M : ℕ) (T : ScaleTree), ValidScaleTree P r M T ∧
        2 * scaleS T P M ≤ bound ∧
        ∀ Q ∈ scaleTreePartitionChain T P M (Fin.last M), Q.size < bound := by
    have hroot := h61.2.2
    rcases hres : buildScaleTreeRoot r P with ⟨τ?, S_out, M⟩
    rw [hres] at hroot
    cases τ? with
    | none =>
      left
      obtain ⟨_, _, hNone⟩ := hroot
      have hEmpty := (h61.1 0 1 P hr (by omega) hP hNone).2
      have hrsub : r - 0 = r := Nat.sub_zero r
      rw [hrsub] at hEmpty
      have h4le : 4 ^ (r + 1) ≤ 2 ^ (36 ^ r) := by
        have h4 : 4 ^ (r + 1) = 2 ^ (2 * (r + 1)) := by
          calc 4 ^ (r + 1) = (2 ^ 2) ^ (r + 1) := by norm_num
            _ = 2 ^ (2 * (r + 1)) := by rw [← pow_mul]
        rw [h4]
        apply Nat.pow_le_pow_right (by norm_num)
        have hgen : ∀ n : ℕ, 1 ≤ n → 2 * (n + 1) ≤ 36 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have : 36 ^ (k + 1) = 36 * 36 ^ k := by ring
            omega
        exact hgen r hr
      have hB : 2 ^ 36 ≤ 2 ^ (36 ^ r) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by omega) 36)
      have hlt : 2 * P < 16 * (2 ^ (36 ^ r)) * (alpha0 (2 * P) + 1) ^ 2 := by
        have h1 : 4 ^ (r + 1) * 1 ≤ 16 * 2 ^ (36 ^ r) := by linarith
        calc 2 * P < 4 ^ (r + 1) * 1 * (alpha0 (2 * P) + 1) ^ 2 := hEmpty
          _ ≤ 16 * 2 ^ (36 ^ r) * (alpha0 (2 * P) + 1) ^ 2 :=
            Nat.mul_le_mul_right _ h1
      have h6lt : 2 * P < (2 ^ (36 ^ r)) ^ 6 := by
        rcases w_lt_pow6_of_empty (2 ^ (36 ^ r)) (2 * P) hB hlt with h | h
        · exact h.elim
        · exact h
      have hexp : 6 ≤ 6 ^ r := Nat.le_self_pow (by omega) 6
      have hbase_le : 2 ^ (36 ^ r) ≤ max (alphaHierarchy r P) (2 ^ (36 ^ r)) := le_max_right _ _
      exact lt_of_lt_of_le h6lt (le_trans
        (Nat.pow_le_pow_right (by positivity) hexp)
        (Nat.pow_le_pow_left hbase_le (6 ^ r)))
    | some T =>
      right
      obtain ⟨_, hValid, hSM, hSout⟩ := hroot
      have h2S := (h61.2.1 0 1 P hr (by omega) hP).2.2
      rw [Nat.sub_zero] at h2S
      rw [← hSout, ← hSM] at h2S
      have hmax_eq : max 1 (max (alphaHierarchy r P) (2 ^ (36 ^ r))) =
          max (alphaHierarchy r P) (2 ^ (36 ^ r)) := by
        apply max_eq_right
        exact le_trans (Nat.one_le_pow _ _ (by norm_num)) (le_max_right _ _)
      rw [hmax_eq] at h2S
      refine ⟨M, T, hValid, h2S, fun Q hQ => lt_of_lt_of_le (leaf_sizes_lt_two_scaleS P r M T hValid Q hQ) h2S⟩
  have h216 : (2 ^ (36 ^ r)) ^ (6 ^ r) = 2 ^ (216 ^ r) := by
    rw [← pow_mul, ← mul_pow]
    norm_num
  refine ⟨hmain, ?_, ?_⟩
  · intro hreq
    have hal : alphaHierarchy r P ≤ 2 := by
      have hne : {r' : ℕ | 1 ≤ r' ∧ alphaHierarchy r' P ≤ 2}.Nonempty := by
        obtain ⟨_, ⟨htower, hstrict, _, _, _, hiff, _, _, _⟩, _⟩ := Solution.Ackermann.lem_A_1_ack_basic
        have hgrow : ∀ t : ℕ, t + 1 ≤ ackTower (t + 1) 2 := by
          intro t
          induction t with
          | zero =>
            have h0 : 2 ^ 2 ≤ ackTower 1 2 := htower 1 2 (by omega)
            exact le_trans (by decide : 0 + 1 ≤ 2 ^ 2) h0
          | succ t iht =>
            have hup : ackTower (t + 2) 2 = ackTower (t + 1) 4 := by
              change ackTower ((t + 1) + 1) (0 + 2) = ackTower (t + 1) 4
              rw [ackTower]
              have h4 : ackTower (t + 2) 1 = 4 := by
                change ackTower ((t + 1) + 1) 1 = 4
                rw [ackTower]
              rw [h4]
            have hmono := hstrict (t + 1) 2 4 (by omega) (by omega)
            rw [hup]; omega
        refine ⟨P, hP, (hiff P 2 P hP (by omega) hP).2 ?_⟩
        have hPeq : P - 1 + 1 = P := by omega
        have hgt := hgrow (P - 1)
        rwa [hPeq] at hgt
      rw [hreq]
      exact (Nat.sInf_mem hne).2
    have hmax : max (alphaHierarchy r P) (2 ^ (36 ^ r)) = 2 ^ (36 ^ r) := by
      apply max_eq_right
      calc alphaHierarchy r P ≤ 2 := hal
        _ = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (36 ^ r) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
    have hbound_eq : bound = 2 ^ (216 ^ r) := by
      dsimp only [bound]; rw [hmax, h216]
    rcases hmain with hlt | ⟨M, T, hValid, _, hleaf⟩
    · left; rw [hbound_eq] at hlt; omega
    · right; rw [hbound_eq] at hleaf; exact ⟨M, T, hValid, hleaf⟩
  · intro hr1
    subst hr1
    have hbe : bound = (max (alphaHierarchy 1 P) (2 ^ 36)) ^ 6 := by
      simp [bound]
    rcases hmain with hlt | ⟨M, T, hValid, _, hleaf⟩
    · left; rwa [← hbe]
    · right; refine ⟨M, T, hValid, fun Q hQ => hbe ▸ hleaf Q hQ⟩

/-! ## 7. Section 2 Warm-Up Results (`sec:warmup`) -/

private theorem hscaleTree_r2_isScale :
    let T : ScaleTree := .internal [.internal [.leaf 1, .leaf 2], .internal [.leaf 3]]
    IsScaleTree 2 3 T ∧
      pathWeight [1] = 4 ∧ pathWeight [2] = 16 ∧
      leafWeight T 1 = 16 ∧ leafWeight T 2 = 64 ∧
      pathWeight [1, 3] = 144 ∧ leafWeight T 3 = 64 := by
  refine ⟨⟨by omega, by omega, ?_, rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [ScaleTree.AllInternalNonempty]
  · intro entry hentry
    simp [ScaleTree.leafEntries, ScaleTree.leafEntriesChildren] at hentry
    rcases hentry with rfl | rfl | rfl <;> norm_num

private theorem ackermann_six_ge_64 : 64 ≤ ackermann 6 1 :=
  Solution.Ackermann.lem_A_1_ack_basic.1.2.2.2.1 6 (by omega)

private theorem quad_lt_pow_pred (a : ℕ) (ha : 17 ≤ a) :
    32 * (a + 1) ^ 2 < 2 ^ (a - 1) := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_step : 32 * (k + 2) ^ 2 ≤ 2 * (32 * (k + 1) ^ 2) := by nlinarith
    have hpow_step : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow_step]
    exact lt_of_le_of_lt hk_step (Nat.mul_lt_mul_of_pos_left ih (by omega))

private theorem two_mul_le_two_pow (x : ℕ) (hx : 2 ≤ x) : 2 * x ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hstep : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    omega

private theorem warmup_reset_trace_core (a6 m P : ℕ)
    (ha6 : 64 ≤ a6) (hm_eq : m + 1 = a6) (hP_eq : P = ackermann m 1)
    (ha6_def : a6 = ackermann 6 1) :
    let T : ScaleTree :=
      .internal [.internal [.leaf 1, .leaf 2], .internal [.leaf 3]]
    pathWeight [1] = 4 ∧
    pathWeight [2] = 16 ∧
    leafWeight T 1 = 16 ∧
    leafWeight T 2 = 64 ∧
    pathWeight [1, 3] = 144 ∧
    leafWeight T 3 = 64 ∧
    scaleI T P 1 = a6 + 1 ∧
    scaleS T P 1 = 16 * (a6 + 1) ^ 2 ∧
    2 * scaleS T P 1 ≤ P ∧
    scaleI T P 2 = 8 ∧
    scaleS T P 2 = 4096 ∧
    2 * scaleS T P 2 ≤ scaleS T P 1 ∧
    scaleI T P 3 = 5 ∧
    pathWeight [1, 3] * (scaleI T P 3) ^ 2 = 3600 ∧
    2 * 3600 > scaleS T P 2 ∧
    scaleS T P 3 = 1600 ∧
    2 * scaleS T P 3 ≤ scaleS T P 2 ∧
    ValidScaleTree P 2 3 T := by
  have hA1 := Solution.Ackermann.lem_A_1_ack_basic
  let T : ScaleTree := .internal [.internal [.leaf 1, .leaf 2], .internal [.leaf 3]]
  obtain ⟨hIsScale, hpw1, hpw2, hlw1, hlw2, hpw13, hlw3⟩ := hscaleTree_r2_isScale
  have hm_ge : 63 ≤ m := by omega
  have hPm : 2 ^ m ≤ P := hP_eq ▸ hA1.1.2.2.2.1 m (by omega)
  have hP_ge2 : 2 ≤ P := le_trans (Nat.le_self_pow (by omega) 2) hPm
  have hP_pos : 1 ≤ P := by omega
  -- Step 1: `α_0(2 P) = m + 1 = a6`
  have h2P_lo : ackermann m 1 < 2 * P := by rw [← hP_eq]; omega
  have h2P_hi : 2 * P ≤ ackermann (m + 1) 1 := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have hunf : ackermann (m + 1) 1 = ackermann (m - 1) (ackermann m 1) := by
      rw [show m + 1 = k + 3 by omega, show m - 1 = k + 1 by omega, hk]
      exact ackermann_col1_step k
    rw [hunf, ← hP_eq]
    exact le_trans (two_mul_le_two_pow P hP_ge2)
      ((hA1.1.2.2.1 (m - 1) P (by omega) hP_pos).2)
  have ha0_2P : alpha0 (2 * P) = a6 := by
    rw [← hm_eq]
    exact alpha0_eq_of_between (2 * P) m (by omega) h2P_lo h2P_hi
  have hi1 : scaleI T P 1 = a6 + 1 := by simp [scaleI, scaleS, ha0_2P]
  have hS1 : scaleS T P 1 = 16 * (a6 + 1) ^ 2 := by
    change leafWeight T 1 * (alpha0 (2 * P) + 1) ^ 2 = 16 * (a6 + 1) ^ 2
    rw [hlw1, ha0_2P]
  have hS1_half : 2 * scaleS T P 1 ≤ P := by
    rw [hS1, show 2 * (16 * (a6 + 1) ^ 2) = 32 * (a6 + 1) ^ 2 by ring]
    have hq : 32 * (a6 + 1) ^ 2 < 2 ^ m := by
      have hm_sub : a6 - 1 = m := by omega
      rw [← hm_sub]; exact quad_lt_pow_pred a6 (by omega)
    exact le_trans (le_of_lt hq) hPm
  -- Step 2: `α_0(2 N_1) = 7`, `i_2 = 8`, `N_2 = 4096`
  have h2S1_lo : ackermann 6 1 < 2 * scaleS T P 1 := by
    rw [hS1, ← ha6_def]; nlinarith
  have h2S1_hi : 2 * scaleS T P 1 ≤ ackermann 7 1 := by
    rw [hS1, show 2 * (16 * (a6 + 1) ^ 2) = 32 * (a6 + 1) ^ 2 by ring]
    have h7unf : ackermann 7 1 = ackermann 5 a6 := by
      rw [ha6_def]; exact ackermann_col1_step 4
    have hpow := (hA1.1.2.2.1 5 a6 (by omega) (by omega)).2
    have h2le : 2 ^ (a6 - 1) ≤ 2 ^ a6 :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.sub_le a6 1)
    rw [h7unf]
    exact le_trans (le_of_lt (quad_lt_pow_pred a6 (by omega))) (le_trans h2le hpow)
  have ha0_2S1 : alpha0 (2 * scaleS T P 1) = 7 :=
    alpha0_eq_of_between (2 * scaleS T P 1) 6 (by omega) h2S1_lo h2S1_hi
  have hi2 : scaleI T P 2 = 8 := by simp [scaleI, ha0_2S1]
  have hS2 : scaleS T P 2 = 4096 := by
    change leafWeight T 2 * (alpha0 (2 * scaleS T P 1) + 1) ^ 2 = 4096
    rw [hlw2, ha0_2S1]; norm_num
  have hS2_half : 2 * scaleS T P 2 ≤ scaleS T P 1 := by
    rw [hS2, hS1]; nlinarith
  -- Step 3: `α_0(2 N_2) = α_0(8192) = 4`, `i_3 = 5`
  have hA3_eq : ackermann 3 1 = 16 := by decide
  have hA4_ge : 8192 ≤ ackermann 4 1 := by
    have h := ackermann_col1_ge_pow_pow 4 (by omega)
    exact le_trans (by decide : 8192 ≤ 2 ^ (2 ^ 4)) h
  have ha0_8192 : alpha0 (2 * scaleS T P 2) = 4 := by
    rw [hS2]
    exact alpha0_eq_of_between (2 * 4096) 3 (by omega) (by rw [hA3_eq]; norm_num) hA4_ge
  have hi3 : scaleI T P 3 = 5 := by simp [scaleI, ha0_8192]
  have hS3 : scaleS T P 3 = 1600 := by
    change leafWeight T 3 * (alpha0 (2 * scaleS T P 2) + 1) ^ 2 = 1600
    rw [hlw3, ha0_8192]; norm_num
  have hS3_half : 2 * scaleS T P 3 ≤ scaleS T P 2 := by rw [hS3, hS2]; norm_num
  have hValid : ValidScaleTree P 2 3 T := by
    refine ⟨hP_pos, hIsScale, fun ℓ => ?_⟩
    fin_cases ℓ
    · exact hS1_half
    · exact hS2_half
    · exact hS3_half
  exact ⟨hpw1, hpw2, hlw1, hlw2, hpw13, hlw3, hi1, hS1, hS1_half, hi2, hS2, hS2_half,
    hi3, by rw [hpw13, hi3]; norm_num, by rw [hS2]; decide, hS3, hS3_half, hValid⟩

/-- Exact miniature height-2 reset trace from `main_v3.tex` Figure `fig:reset-trace`
(lines 575–581). -/
theorem warmup_reset_trace_r2 :
    let m : ℕ := ackermann 6 1 - 1
    let P : ℕ := ackermann m 1
    let T : ScaleTree :=
      .internal [.internal [.leaf 1, .leaf 2], .internal [.leaf 3]]
    pathWeight [1] = 4 ∧
    pathWeight [2] = 16 ∧
    leafWeight T 1 = 16 ∧
    leafWeight T 2 = 64 ∧
    pathWeight [1, 3] = 144 ∧
    leafWeight T 3 = 64 ∧
    scaleI T P 1 = ackermann 6 1 + 1 ∧
    scaleS T P 1 = 16 * (ackermann 6 1 + 1) ^ 2 ∧
    2 * scaleS T P 1 ≤ P ∧
    scaleI T P 2 = 8 ∧
    scaleS T P 2 = 4096 ∧
    2 * scaleS T P 2 ≤ scaleS T P 1 ∧
    scaleI T P 3 = 5 ∧
    pathWeight [1, 3] * (scaleI T P 3) ^ 2 = 3600 ∧
    2 * 3600 > scaleS T P 2 ∧
    scaleS T P 3 = 1600 ∧
    2 * scaleS T P 3 ≤ scaleS T P 2 ∧
    ValidScaleTree P 2 3 T :=
  warmup_reset_trace_core (ackermann 6 1) (ackermann 6 1 - 1) (ackermann (ackermann 6 1 - 1) 1)
    ackermann_six_ge_64
    (Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 64) ackermann_six_ge_64))
    rfl rfl

private noncomputable def starPlus (u : ℕ) : ℕ :=
  if u ≤ 4 then 1
  else if _h : alpha0 u + 1 < u then 1 + starPlus (alpha0 u + 1)
  else 1
termination_by u

private theorem alpha0_succ_lt (u : ℕ) (hu : 5 ≤ u) : alpha0 u + 1 < u := by
  have hlog := (Solution.Ackermann.lem_A_1_ack_basic.1.2.2.2.2.2.2.1 u (by omega)).1
  by_cases hu8 : u ≤ 16
  · have h3 : ackermann 3 1 = 16 := by decide
    have := alpha0_le_of_le_ack u 3 (by omega) (by omega)
    omega
  · have hlt : Nat.clog 2 u + 1 < u := by
      have hpow : ∀ n : ℕ, 17 ≤ n → n ≤ 2 ^ (n - 2) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
            have : k + 1 - 2 = (k - 2) + 1 := by omega
            rw [this, pow_succ']
          rw [this]; omega
      have hclog := Nat.clog_mono_right 2 (hpow u (by omega))
      rw [Nat.clog_pow 2 (u - 2) (by norm_num)] at hclog
      omega
    omega

private theorem starPlus_le_of_iterate (t u : ℕ)
    (h : (fun x : ℕ => alpha0 x + 1)^[t] u ≤ 4) : starPlus u ≤ t + 1 := by
  induction t generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at h
    unfold starPlus; simp [h]
  | succ t ih =>
    by_cases hu : u ≤ 4
    · unfold starPlus; simp [hu]
    · have hlt : alpha0 u + 1 < u := alpha0_succ_lt u (by omega)
      rw [starPlus, ite_eq_right hu, dite_eq_left hlt]
      rw [Function.iterate_succ_apply] at h
      have hih := ih (alpha0 u + 1) h
      omega

private theorem alpha0_iter_alpha1_le_four (n : ℕ) :
    alpha0^[alphaHierarchy 1 n - 1] n ≤ 4 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n ≤ 4
    · have h1 : alphaHierarchy 1 n = 1 := by simp [alphaHierarchy, starIterate, hn]
      rw [h1]; simpa using hn
    · have ha_lt : alpha0 n < n :=
        Solution.Ackermann.lem_A_1_ack_basic.1.2.2.2.2.2.2.2 n (by omega)
      have hstep : alphaHierarchy 1 n = 1 + alphaHierarchy 1 (alpha0 n) := by
        change starIterate alpha0 n = 1 + starIterate alpha0 (alpha0 n)
        rw [starIterate, ite_eq_right hn, dite_eq_left ha_lt]
      have hpos : 1 ≤ alphaHierarchy 1 (alpha0 n) := by
        change 1 ≤ starIterate alpha0 (alpha0 n)
        unfold starIterate; split_ifs <;> omega
      rw [hstep]
      have hsub : 1 + alphaHierarchy 1 (alpha0 n) - 1 = (alphaHierarchy 1 (alpha0 n) - 1) + 1 := by
        omega
      rw [hsub, Function.iterate_succ_apply]
      exact ih (alpha0 n) ha_lt

private theorem singleton_scaleTree_valid (P : ℕ) (hP : 200 ≤ P) :
    ValidScaleTree P 1 1 (.internal [.leaf 1]) := by
  have hA1 := Solution.Ackermann.lem_A_1_ack_basic
  refine ⟨by omega, ⟨le_rfl, le_rfl, by simp [ScaleTree.AllInternalNonempty], by decide, ?_⟩, ?_⟩
  · intro e he
    simp [ScaleTree.leafEntries, ScaleTree.leafEntriesChildren] at he
    rcases he with ⟨rfl, rfl⟩; norm_num
  · intro ℓ
    fin_cases ℓ
    have hlw : leafWeight (.internal [.leaf 1]) 1 = 4 := by decide
    change 2 * (leafWeight (.internal [.leaf 1]) 1 * (alpha0 (2 * P) + 1) ^ 2) ≤ P
    rw [hlw]
    by_cases hle : 2 * P ≤ ackermann 4 1
    · have ha4 : alpha0 (2 * P) ≤ 4 := alpha0_le_of_le_ack (2 * P) 4 (by omega) hle
      have : (alpha0 (2 * P) + 1) ^ 2 ≤ 25 := by nlinarith
      omega
    · have ha_ge5 : 5 ≤ alpha0 (2 * P) := by
        by_contra hlt
        have hle4 : alpha0 (2 * P) ≤ 4 := by omega
        have hspec := alpha0_spec_le (2 * P)
        have hm := ackermann_row_mono_ge (alpha0 (2 * P)) 4 1 (by omega) hle4
        omega
      set k := alpha0 (2 * P) - 1
      have hk4 : 4 ≤ k := by omega
      have hlt_2P : ackermann k 1 < 2 * P := by
        by_contra hge
        have : alpha0 (2 * P) ≤ k := alpha0_le_of_le_ack (2 * P) k (by omega) (by omega)
        omega
      have hpow : 2 ^ (2 ^ k) ≤ ackermann k 1 := ackermann_col1_ge_pow_pow k hk4
      have hquad : ∀ s : ℕ, 4 ≤ s → 16 * (s + 2) ^ 2 < 2 ^ (2 ^ s) := by
        intro s hs
        induction s, hs using Nat.le_induction with
        | base => norm_num
        | succ t ht iht =>
          have ht1 : 16 * (t + 3) ^ 2 ≤ 2 * (16 * (t + 2) ^ 2) := by nlinarith
          have ht2 : 2 * 2 ^ (2 ^ t) ≤ 2 ^ (2 ^ (t + 1)) := by
            have h1 : 2 ^ t + 1 ≤ 2 ^ (t + 1) := by
              have : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by norm_num)
              have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
              omega
            calc 2 * 2 ^ (2 ^ t) = 2 ^ (2 ^ t + 1) := by ring
              _ ≤ 2 ^ (2 ^ (t + 1)) := Nat.pow_le_pow_right (by norm_num) h1
          exact lt_of_le_of_lt ht1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left iht (by norm_num)) ht2)
      have hquad_k := hquad k hk4
      have ha_eq : alpha0 (2 * P) + 1 = k + 2 := by omega
      rw [ha_eq]
      omega

/-- Shared pass theorem (`thm_5_2_mod3_pass` witness) so §2 Warm-Up uses it directly. -/
theorem mod3_pass_witness :
    ∃ C_pass : ℝ, 0 < C_pass ∧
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
  let w_lem_A_1 := Solution.Ackermann.lem_A_1_ack_basic
  let w_lem_2_3 := @Solution.BSTProjections.lem_3_1_bst_projection
  let w_prop_3_2 := Solution.TamariPreorder.prop_4_1_right_reach
  let w_lem_2_8 := Solution.FoldedLaws.lem_3_6_folded_laws
  let w_lem_4_3 := Solution.ScaleWeights.lem_5_1_tree_weights
  let w_thm_3_1 := Solution.Cascades.thm_2_3_mod2_cascade
  let w_lem_4_4 {M : ℕ} := Solution.BucketLeafB1.lem_5_2_bucket_leaf w_lem_2_8 (M := M)
  let w_lem_4_5 := Solution.BucketLeafB1.lem_5_3_bucket_b1 w_lem_2_8 w_lem_4_3
  let w_lem_4_6 := Solution.BucketLeafB1.lem_5_4_bucket_b3_intra w_lem_2_8 w_lem_4_3
  let w_lem_4_7 := Solution.BucketB3PostEscape.lem_5_5_b3_post
  let w_lem_4_8 := Solution.BucketB3PostEscape.lem_5_6_b3_escape w_lem_2_8 w_lem_4_3
  let w_lem_4_9 := Solution.BucketB3PostEscape.lem_5_7_b3_quotient w_lem_2_3
  let w_lem_4_11 := Solution.BucketB3GapsExit.lem_5_9_bucket_b3_exit
    w_lem_A_1 w_lem_2_3 w_lem_2_8 w_prop_3_2 w_lem_4_3 (@w_lem_4_4)
    w_lem_4_5 w_lem_4_6 w_lem_4_7 w_lem_4_8 w_lem_4_9
  exact Solution.BucketB2Pass.thm_2_5_mod3_pass
    w_lem_2_8 w_thm_3_1 w_lem_4_3 (@w_lem_4_4) w_lem_4_5 w_lem_4_11

/-- **Warm-Up (§2, Eq. line 521):** Pettie's `O(P · α*(P))` bound derived directly from
iterating the single-leaf (`r = 1, M = 1`) scale-tree contraction pass (`thm_5_2_mod3_pass`). -/
theorem warmup_pettie_alpha_star :
    ∃ C_pass : ℝ, 0 < C_pass ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
        (proc.J : ℝ) ≤
          C_pass * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 7 * (P : ℝ) := by
  obtain ⟨C_pass, hCpos, hPass⟩ := mod3_pass_witness
  refine ⟨C_pass, hCpos, ?_⟩
  have hsmall : ∀ (P : ℕ), 1 ≤ P → P < 200 → ∀ proc : FoldedPopProcess P,
      (proc.J : ℝ) ≤ 7 * (P : ℝ) := by
    intro P hP hlt proc
    have hbis := (hPass P hP proc).2
    have hclog : Nat.clog 2 P ≤ 8 := by
      have : P ≤ 2 ^ 8 := by omega
      have := Nat.clog_mono_right 2 this
      rwa [Nat.clog_pow 2 8 (by norm_num)] at this
    have hle : proc.J ≤ 7 * P := by
      calc proc.J ≤ P * (Nat.clog 2 P - 1) := hbis
        _ ≤ P * 7 := Nat.mul_le_mul_left P (by omega)
        _ = 7 * P := by ring
    exact_mod_cast hle
  have hmain : ∀ (u : ℕ) (P : ℕ), 1 ≤ P → alpha0 (2 * P) ≤ u →
      ∀ proc : FoldedPopProcess P,
        (proc.J : ℝ) ≤ C_pass * (starPlus u : ℝ) * (P : ℝ) + 7 * (P : ℝ) := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
      intro P hP ha proc
      by_cases hP200 : P < 200
      · have hs := hsmall P hP hP200 proc
        have : (0 : ℝ) ≤ C_pass * (starPlus u : ℝ) * (P : ℝ) := by positivity
        linarith
      · have hValid := singleton_scaleTree_valid P (by omega)
        obtain ⟨hQsz, hQsum, subProcs, hJ⟩ := (hPass P hP proc).1 1 1 (.internal [.leaf 1]) hValid
        have hlw : leafWeight (.internal [.leaf 1]) 1 = 4 := by decide
        have hS1_eq : scaleS (.internal [.leaf 1]) P 1 = 4 * (alpha0 (2 * P) + 1) ^ 2 := by
          simp [scaleS, hlw]
        have hsum_cast : ∀ (leaves : List IntervalBlock)
            (sub : (Q : IntervalBlock) → Q ∈ leaves → FoldedPopProcess Q.size) (k : ℝ),
            (∀ Q (hQ : Q ∈ leaves), ((sub Q hQ).J : ℝ) ≤ k * (Q.size : ℝ)) →
            ((leaves.attach.map (fun ⟨Q, hQ⟩ => (sub Q hQ).J)).sum : ℝ) ≤
              k * ((leaves.map IntervalBlock.size).sum : ℝ) := by
          intro leaves sub k hbd
          induction leaves with
          | nil => simp
          | cons A rs ihs =>
            simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map,
              Nat.cast_add]
            have hA := hbd A List.mem_cons_self
            have hrest := ihs (fun Q hQ => sub Q (List.mem_cons_of_mem A hQ))
              (fun Q hQ => hbd Q (List.mem_cons_of_mem A hQ))
            exact le_trans (add_le_add hA hrest) (le_of_eq (by ring))
        by_cases hu4 : u ≤ 4
        · have hsp : starPlus u = 1 := by unfold starPlus; simp [hu4]
          have hleaves_le : ∀ Q (hQ : Q ∈ scaleTreePartitionChain (.internal [.leaf 1]) P 1 (Fin.last 1)),
              ((subProcs Q hQ).J : ℝ) ≤ 7 * (Q.size : ℝ) := by
            intro Q hQ
            obtain ⟨hQ1, hQlt⟩ := hQsz Q hQ
            rw [hS1_eq] at hQlt
            have hQ200 : Q.size < 200 := by
              have : alpha0 (2 * P) ≤ 4 := le_trans ha hu4
              have : (alpha0 (2 * P) + 1) ^ 2 ≤ 25 := by nlinarith
              omega
            exact hsmall Q.size hQ1 hQ200 (subProcs Q hQ)
          have hsub := hsum_cast _ subProcs 7 hleaves_le
          rw [hQsum] at hsub
          rw [hsp]; simp only [Nat.cast_one, mul_one] at hJ ⊢
          linarith
        · have hlt_u : alpha0 u + 1 < u := alpha0_succ_lt u (by omega)
          have hsp : starPlus u = 1 + starPlus (alpha0 u + 1) := by
            rw [starPlus, ite_eq_right hu4, dite_eq_left hlt_u]
          have hA1 := Solution.Ackermann.lem_A_1_ack_basic
          have hleaves_le : ∀ Q (hQ : Q ∈ scaleTreePartitionChain (.internal [.leaf 1]) P 1 (Fin.last 1)),
              ((subProcs Q hQ).J : ℝ) ≤
                (C_pass * (starPlus (alpha0 u + 1) : ℝ) + 7) * (Q.size : ℝ) := by
            intro Q hQ
            obtain ⟨hQ1, hQlt⟩ := hQsz Q hQ
            rw [hS1_eq] at hQlt
            have h2Q_le : 2 * Q.size ≤ 2 ^ 20 * u ^ 6 := by
              have ha1 : alpha0 (2 * P) + 1 ≤ 2 * u := by omega
              have hsq : (alpha0 (2 * P) + 1) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
              have h2Q : 2 * Q.size ≤ 16 * (alpha0 (2 * P) + 1) ^ 2 := by omega
              have hu2 : u ^ 2 ≤ u ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
              have : 16 * (4 * u ^ 2) ≤ 2 ^ 20 * u ^ 6 := by
                have : 64 * u ^ 2 ≤ 2 ^ 20 * u ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
                calc 16 * (4 * u ^ 2) = 64 * u ^ 2 := by ring
                  _ ≤ 2 ^ 20 * u ^ 2 := this
                  _ ≤ 2 ^ 20 * u ^ 6 := Nat.mul_le_mul_left _ hu2
              omega
            have ha_Q : alpha0 (2 * Q.size) ≤ alpha0 u + 1 := by
              calc alpha0 (2 * Q.size)
                  ≤ alpha0 (2 ^ 20 * u ^ 6) :=
                    hA1.1.2.2.2.2.1 (2 * Q.size) (2 ^ 20 * u ^ 6) (by omega) h2Q_le
                _ ≤ alpha0 u + 1 := hA1.2.2.2.2 u (by omega)
            have hres := ih (alpha0 u + 1) hlt_u Q.size hQ1 ha_Q (subProcs Q hQ)
            linarith
          have hsub := hsum_cast _ subProcs (C_pass * (starPlus (alpha0 u + 1) : ℝ) + 7) hleaves_le
          rw [hQsum] at hsub
          rw [hsp]
          push_cast
          simp only [Nat.cast_one, mul_one] at hJ
          linarith
  intro P hP proc
  by_cases hP200 : P < 200
  · have := hsmall P hP hP200 proc
    have : (0 : ℝ) ≤ C_pass * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) := by positivity
    linarith
  · have hA1 := Solution.Ackermann.lem_A_1_ack_basic
    set t := alphaHierarchy 1 (2 * P) - 1
    have hgt4 : ¬ (2 * P ≤ 4) := by omega
    have ha1_ge2 : 2 ≤ alphaHierarchy 1 (2 * P) := by
      have ha_lt : alpha0 (2 * P) < 2 * P := hA1.1.2.2.2.2.2.2.2 (2 * P) (by omega)
      change 2 ≤ starIterate alpha0 (2 * P)
      rw [starIterate, ite_eq_right hgt4, dite_eq_left ha_lt]
      have h1 : 1 ≤ starIterate alpha0 (alpha0 (2 * P)) := by
        unfold starIterate; split_ifs <;> omega
      omega
    have ht1 : 1 ≤ t := by omega
    have hiter : (fun x : ℕ => alpha0 x + 1)^[t] (alpha0 (2 * P)) ≤ 4 := by
      have h1 := hA1.2.2.2.1 t (alpha0 (2 * P)) ht1 (alpha0_pos (2 * P))
      have h2 : alpha0^[t] (alpha0 (2 * P)) = alpha0 (alpha0^[t] (2 * P)) := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      have h3 : alpha0^[t] (2 * P) ≤ 4 := alpha0_iter_alpha1_le_four (2 * P)
      have h4 : alpha0 (alpha0^[t] (2 * P)) ≤ 2 := by
        by_cases h0 : alpha0^[t] (2 * P) = 0
        · rw [h0, alpha0_zero]; omega
        · exact alpha0_le_of_le_ack _ 2 (by omega) (by
            have : ackermann 2 1 = 4 := by decide
            omega)
      omega
    have hsp_le : starPlus (alpha0 (2 * P)) ≤ alphaHierarchy 1 P + 1 := by
      have h1 := starPlus_le_of_iterate t (alpha0 (2 * P)) hiter
      have h2 := hA1.2.1.2.2.2.2.2.2.1 P hP
      omega
    have hm := hmain (alpha0 (2 * P)) P hP le_rfl proc
    have hsp_real : (starPlus (alpha0 (2 * P)) : ℝ) ≤ (alphaHierarchy 1 P : ℝ) + 1 := by
      exact_mod_cast hsp_le
    have hPnn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    calc (proc.J : ℝ)
        ≤ C_pass * (starPlus (alpha0 (2 * P)) : ℝ) * (P : ℝ) + 7 * (P : ℝ) := hm
      _ ≤ C_pass * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 7 * (P : ℝ) := by
          gcongr

/-- **Warm-Up (§2, lines 525–536):** Repeating height-`1` flat multi-scale passes compresses
`P ↦ poly(α*(P))` and yields `J(H̃) = O(P · α**(P))` (beating Pettie's `α*` bound). -/
theorem warmup_height1_flat_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
        (proc.J : ℝ) ≤ C * (P : ℝ) * (alphaHierarchy 2 P : ℝ) := by
  obtain ⟨C_pass, hCpos, hPass⟩ := mod3_pass_witness
  have hA1 := Solution.Ackermann.lem_A_1_ack_basic
  let C : ℝ := 2 * C_pass + 216
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  have hbis_216 : ∀ (N : ℕ), 1 ≤ N → N < 2 ^ 216 → ∀ p : FoldedPopProcess N,
      (p.J : ℝ) ≤ 216 * (N : ℝ) := by
    intro N hN hlt p
    have hbis := (hPass N hN p).2
    have hclog : Nat.clog 2 N ≤ 216 := by
      have := Nat.clog_mono_right 2 (le_of_lt hlt)
      rwa [Nat.clog_pow 2 216 (by norm_num)] at this
    have hle : p.J ≤ 216 * N := by
      calc p.J ≤ N * (Nat.clog 2 N - 1) := hbis
        _ ≤ N * 216 := Nat.mul_le_mul_left N (by omega)
        _ = 216 * N := by ring
    exact_mod_cast hle
  have hsum_cast : ∀ (leaves : List IntervalBlock)
      (sub : (Q : IntervalBlock) → Q ∈ leaves → FoldedPopProcess Q.size) (k : ℝ),
      (∀ Q (hQ : Q ∈ leaves), ((sub Q hQ).J : ℝ) ≤ k * (Q.size : ℝ)) →
      ((leaves.attach.map (fun ⟨Q, hQ⟩ => (sub Q hQ).J)).sum : ℝ) ≤
        k * ((leaves.map IntervalBlock.size).sum : ℝ) := by
    intro leaves sub k hbd
    induction leaves with
    | nil => simp
    | cons A rs ihs =>
      simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Nat.cast_add]
      have hA := hbd A List.mem_cons_self
      have hrest := ihs (fun Q hQ => sub Q (List.mem_cons_of_mem A hQ))
        (fun Q hQ => hbd Q (List.mem_cons_of_mem A hQ))
      exact le_trans (add_le_add hA hrest) (le_of_eq (by ring))
  -- One height-1 step decomposes any `p` into pieces `< (max(α_1(N), 2^36))^6` at additive cost `≤ C_pass * N`.
  have hstep_pass : ∀ (N : ℕ) (hN : 1 ≤ N) (p : FoldedPopProcess N) (k : ℝ),
      (∀ (M' : ℕ) (hM' : 1 ≤ M'), M' < (max (alphaHierarchy 1 N) (2 ^ 36)) ^ 6 →
        ∀ q : FoldedPopProcess M', (q.J : ℝ) ≤ k * (M' : ℝ)) →
      (p.J : ℝ) ≤ (C_pass + k) * (N : ℝ) := by
    intro N hN p k hleaf
    rcases (thm_6_1_mod4_contraction_v3 N 1 hN le_rfl).2.2 rfl with hsmall | ⟨M, T, hValid, hlt⟩
    · have hNlt : N < (max (alphaHierarchy 1 N) (2 ^ 36)) ^ 6 := by omega
      have hq := hleaf N hN hNlt p
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    · obtain ⟨hQsz, hQsum, subProcs, hJ⟩ := (hPass N hN p).1 1 M T hValid
      have hsum := hsum_cast _ subProcs k (fun Q hQ =>
        hleaf Q.size (hQsz Q hQ).1 (hlt Q hQ) (subProcs Q hQ))
      rw [hQsum] at hsum
      simp only [Nat.cast_one, mul_one] at hJ
      linarith
  -- Arithmetic: for `u ≥ 2^36`, `(alphaHierarchy 1 (u^6))^6 < u`
  have hpow6_lt : ∀ k : ℕ, 36 ≤ k → (k + 1) ^ 6 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      have hreal : ((t + 2 : ℝ) / (t + 1 : ℝ)) ^ 6 ≤ 2 := by
        have htpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        have hfrac : (t + 2 : ℝ) / (t + 1 : ℝ) ≤ (38 : ℝ) / 37 := by
          rw [div_le_div_iff₀ htpos (by norm_num)]
          have : (36 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          linarith
        calc ((t + 2 : ℝ) / (t + 1 : ℝ)) ^ 6
            ≤ ((38 : ℝ) / 37) ^ 6 := by gcongr
          _ ≤ 2 := by norm_num
      have htpos : (0 : ℝ) < ((t : ℝ) + 1) ^ 6 := by positivity
      have hnat : (t + 2) ^ 6 ≤ 2 * (t + 1) ^ 6 := by
        have : ((t + 2 : ℝ) ^ 6) ≤ 2 * ((t + 1 : ℝ) ^ 6) := by
          rw [div_pow, div_le_iff₀ htpos] at hreal; linarith
        exact_mod_cast this
      have hpow_step : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      rw [hpow_step]
      have h2lt : 2 * (t + 1) ^ 6 < 2 * 2 ^ t := by omega
      exact lt_of_le_of_lt hnat h2lt
  have hlin_pow : ∀ k : ℕ, 6 ≤ k → 6 * k + 6 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ t ht ih => rw [pow_succ']; omega
  have hshrink : ∀ u : ℕ, 2 ^ 36 ≤ u → (alphaHierarchy 1 (u ^ 6)) ^ 6 < u := by
    intro u hu
    set k := Nat.log 2 u
    have hk_ge : 36 ≤ k := Nat.le_log_of_pow_le (by norm_num) hu
    have h2k_le : 2 ^ k ≤ u := Nat.pow_log_le_self 2 (by omega)
    have hu_lt : u < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) u
    have hu6_lt : u ^ 6 + 16 < 2 ^ (6 * k + 7) := by
      have h1 : u ^ 6 < (2 ^ (k + 1)) ^ 6 := Nat.pow_lt_pow_left hu_lt (by norm_num)
      have h2 : (2 ^ (k + 1)) ^ 6 = 2 ^ (6 * k + 6) := by rw [← pow_mul]; ring_nf
      have h3 : 16 ≤ 2 ^ (6 * k + 6) :=
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (6 * k + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ (6 * k + 7) = 2 ^ (6 * k + 6) + 2 ^ (6 * k + 6) := by
        rw [pow_succ]; ring
      omega
    have hlog1 : Nat.log 2 (u ^ 6 + 16) ≤ 6 * k + 6 :=
      Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hu6_lt)
    have hlog2 : Nat.log 2 (Nat.log 2 (u ^ 6 + 16)) < k := by
      by_cases hz : Nat.log 2 (u ^ 6 + 16) = 0
      · rw [hz]; simp; omega
      · exact Nat.log_lt_of_lt_pow hz (lt_of_le_of_lt hlog1 (hlin_pow k (by omega)))
    have ha1_le : alphaHierarchy 1 (u ^ 6) ≤ k + 1 := by
      have hu6_pos : 1 ≤ u ^ 6 := Nat.one_le_pow _ _ (by omega)
      have hb := (hA1.2.1.2.2.2.2.2.2.2.1 1 (u ^ 6) le_rfl hu6_pos).2.1
      omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_left ha1_le 6)
      (lt_of_lt_of_le (hpow6_lt k hk_ge) h2k_le)
  have ha2_pos : ∀ N : ℕ, 1 ≤ alphaHierarchy 2 N := by
    intro N; change 1 ≤ starIterate (alphaHierarchy 1) N
    unfold starIterate; split_ifs <;> omega
  -- Strong induction on `alphaHierarchy 2 P`
  suffices h : ∀ (r : ℕ) (P : ℕ), 1 ≤ P → alphaHierarchy 2 P ≤ r →
      ∀ proc : FoldedPopProcess P, (proc.J : ℝ) ≤ C * (P : ℝ) * (r : ℝ) by
    intro P hP proc
    exact h (alphaHierarchy 2 P) P hP le_rfl proc
  intro r
  induction r with
  | zero =>
    intro P _ hr _
    have := ha2_pos P; omega
  | succ r ih =>
    intro P hP hle proc
    by_cases hu : alphaHierarchy 1 P ≤ 2 ^ 36
    · have hmax : max (alphaHierarchy 1 P) (2 ^ 36) = 2 ^ 36 := max_eq_right hu
      have h1 := hstep_pass P hP proc 216 (fun M' hM' hlt q => by
        rw [hmax] at hlt
        have hlt' : M' < 2 ^ 216 := by simpa only [← pow_mul] using hlt
        exact hbis_216 M' hM' hlt' q)
      have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
      have hPnn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
      have hC1 : C_pass + 216 ≤ C := by dsimp [C]; linarith
      calc (proc.J : ℝ) ≤ (C_pass + 216) * (P : ℝ) := h1
        _ ≤ C * (P : ℝ) := mul_le_mul_of_nonneg_right hC1 hPnn
        _ = C * (P : ℝ) * 1 := by ring
        _ ≤ C * (P : ℝ) * ((r + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hr1 (by positivity)
    · have hu_gt : 2 ^ 36 < alphaHierarchy 1 P := by omega
      have hP_gt4 : ¬ (P ≤ 4) := by
        intro hP4
        have : alphaHierarchy 1 P = 1 := by simp [alphaHierarchy, starIterate, hP4]
        omega
      have ha1_lt_P : alphaHierarchy 1 P < P :=
        hA1.2.1.2.2.2.2.1 1 P le_rfl (by omega)
      have ha2_eq : alphaHierarchy 2 P = 1 + alphaHierarchy 2 (alphaHierarchy 1 P) := by
        change starIterate (alphaHierarchy 1) P =
          1 + starIterate (alphaHierarchy 1) (alphaHierarchy 1 P)
        rw [starIterate, ite_eq_right hP_gt4, dite_eq_left ha1_lt_P]
      have ha2_sub : alphaHierarchy 2 (alphaHierarchy 1 P) ≤ r := by omega
      have hr_pos : 1 ≤ r := by
        have := ha2_pos (alphaHierarchy 1 P); omega
      have hmaxP : max (alphaHierarchy 1 P) (2 ^ 36) = alphaHierarchy 1 P :=
        max_eq_left (le_of_lt hu_gt)
      have hbd := hstep_pass P hP proc (C_pass + C * (r : ℝ)) (fun Q hQ hQlt q => by
        rw [hmaxP] at hQlt
        apply hstep_pass Q hQ q (C * (r : ℝ))
        intro R hR hRlt rproc
        by_cases hQ1 : alphaHierarchy 1 Q ≤ 2 ^ 36
        · rw [max_eq_right hQ1] at hRlt
          have hRlt' : R < 2 ^ 216 := by simpa only [← pow_mul] using hRlt
          have hbis := hbis_216 R hR hRlt' rproc
          have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
          have h216_le : (216 : ℝ) ≤ C * (r : ℝ) := by
            have : (216 : ℝ) ≤ C := by dsimp [C]; linarith
            nlinarith
          exact le_trans hbis (mul_le_mul_of_nonneg_right h216_le (Nat.cast_nonneg R))
        · rw [max_eq_left (by omega)] at hRlt
          have hQa1 : alphaHierarchy 1 Q ≤ alphaHierarchy 1 ((alphaHierarchy 1 P) ^ 6) :=
            hA1.2.1.2.2.2.1 1 Q ((alphaHierarchy 1 P) ^ 6) le_rfl hQ (le_of_lt hQlt)
          have hR_lt_u : R < alphaHierarchy 1 P :=
            lt_of_lt_of_le hRlt (le_trans (Nat.pow_le_pow_left hQa1 6)
              (le_of_lt (hshrink (alphaHierarchy 1 P) (le_of_lt hu_gt))))
          have hRa2 : alphaHierarchy 2 R ≤ r :=
            le_trans (hA1.2.1.2.2.2.1 2 R (alphaHierarchy 1 P) (by omega) hR (le_of_lt hR_lt_u))
              ha2_sub
          simpa [mul_comm, mul_left_comm, mul_assoc] using ih R hR hRa2 rproc)
      have hPnn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
      have hcoeff : C_pass + (C_pass + C * (r : ℝ)) ≤ C * ((r + 1 : ℕ) : ℝ) := by
        push_cast; dsimp [C]; linarith
      calc (proc.J : ℝ)
          ≤ (C_pass + (C_pass + C * (r : ℝ))) * (P : ℝ) := hbd
        _ ≤ (C * ((r + 1 : ℕ) : ℝ)) * (P : ℝ) := mul_le_mul_of_nonneg_right hcoeff hPnn
        _ = C * (P : ℝ) * ((r + 1 : ℕ) : ℝ) := by ring

end Solution.V3Bridge
