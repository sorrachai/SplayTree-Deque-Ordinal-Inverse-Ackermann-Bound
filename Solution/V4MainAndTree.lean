module

public import Challenge.V4Definitions
public import Solution.Ackermann
public import Solution.Contraction
public import Solution.FoldedLaws
public import Solution.V3Bridge

/-!
# `main_v4.tex` Scale-Tree Construction, Section 2 Warm-Up, and Section 6 Assembly

Implements the `main_v4.tex` statements for:
* **Helper predicate**: `IsPassBoundConst` (parametric pass theorem constant `c₀`).
* **Observation 6.2** (`obs_6_2_build_valid_v4`): `W = pathWeight addr` on every recursive call in
  `BuildCallTrace`, exact uniform leaf depth and height `T.height = r`, and coverage of every
  internal address `ν ∈ internalAddrs T`.
* **Theorem 6.1** (`thm_6_1_mod4_contraction_v4`): degree-6 contraction with exact `T.height = r`
  and explicit `2 * scaleS T P M ≤ bound` in all three branches.
* **Lemma 2.1** (`lem_2_1_one_scale_of_pass`, `lem_2_1_one_scale_fp`): single-scale pass
  instantiated at `r = 1, M = 1`.
* **Proposition 2.2** (`folded_J_lt_sq_div_two`, `prop_2_2_alpha_star_of_pass_100`,
  `prop_2_2_alpha_star_of_pass`, `prop_2_2_alpha_star_fp`): trivial quadratic bound `2 * J < P^2`
  and Pettie's `O(P · α*(P))` bound.
* **Section 6 end-to-end assembly** (`alpha1_le_of_le_pow_216`, `eq_6_J_final_section6_of_pass`,
  `thm_1_3_main_section6_of_pass`, `thm_1_3_main_total_of_main`, `thm_1_3_main_section6_default`).
-/

public section

namespace Solution.V4MainAndTree

open SplayTree

/-! ## 1. Parametric Pass-Bound Predicate -/

/-- Predicate capturing a valid multi-scale pass bound constant `C_pass > 0` for
`FoldedPopProcess`. -/
@[expose] def IsPassBoundConst (C_pass : ℝ) : Prop :=
  0 < C_pass ∧
    ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
      ∀ (r M : ℕ) (T : ScaleTree), ValidScaleTree P r M T →
        let leaves := scaleTreePartitionChain T P M (Fin.last M)
        (∀ Q ∈ leaves, 1 ≤ Q.size ∧ Q.size < 2 * scaleS T P M) ∧
        (leaves.map IntervalBlock.size).sum = P ∧
        ∃ subProcs : (Q : IntervalBlock) → Q ∈ leaves → FoldedPopProcess Q.size,
          (proc.J : ℝ) ≤
            C_pass * (r : ℝ) * (P : ℝ) +
              ((leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum : ℝ)

/-! ## 2. Private Helpers for `ScaleTree.height`, `splitIntervalBySize`, and `BuildCallTrace` -/

private theorem foldr_max_eq_of_const (r : ℕ) :
    ∀ xs : List ℕ, xs ≠ [] → (∀ x ∈ xs, x = r) → xs.foldr max 0 = r
  | [], hne, _ => (hne rfl).elim
  | [a], _, hall => by
    have ha : a = r := hall a List.mem_cons_self
    simp [ha]
  | a :: b :: rest, _, hall => by
    have ha : a = r := hall a List.mem_cons_self
    have htl : (b :: rest).foldr max 0 = r :=
      foldr_max_eq_of_const r (b :: rest) (List.cons_ne_nil _ _)
        (fun x hx => hall x (List.mem_cons_of_mem a hx))
    simp [ha, htl]

private theorem scaleTree_height_eq_of_uniform (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T)
    (hdepth : ∀ entry ∈ T.leafEntries, entry.2.length = r) :
    T.height = r := by
  have hM1 : 1 ≤ M := hValid.2.1.2.1
  have hLeaves : T.leaves = List.range' 1 M := hValid.2.1.2.2.2.1
  have hlen : T.leafEntries.length = M := by
    have := congrArg List.length hLeaves
    simpa [ScaleTree.leaves, List.length_map, List.length_range'] using this
  have hne : (T.leafEntries.map (fun e => e.2.length)) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hlen] at this
    omega
  apply foldr_max_eq_of_const r _ hne
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact hdepth e he

private theorem splitIntervalBySize_props (X : IntervalBlock) (S : ℕ)
    (hS : 1 ≤ S) (hXlo : 1 ≤ X.lo) (h2S : 2 * S ≤ X.size) :
    let blocks := splitIntervalBySize X S
    blocks.length = X.size / S ∧
    2 ≤ blocks.length ∧
    (∀ Q ∈ blocks, X.lo ≤ Q.lo ∧ Q.lo ≤ Q.hi ∧ Q.hi ≤ X.hi ∧ S ≤ Q.size ∧ Q.size < 2 * S) ∧
    (∀ idx : ℕ, idx + 1 < blocks.length →
      (blocks[idx]?).elim True (fun Q => Q.size = S)) := by
  have hXle : X.lo ≤ X.hi := by
    by_contra hlt
    simp [IntervalBlock.size, hlt] at h2S
    omega
  have hXsz : X.size = X.hi - X.lo + 1 := by simp [IntervalBlock.size, hXle]
  have hnot : ¬ (S = 0 ∨ X.size < 2 * S) := by omega
  set K := X.size / S
  have hK2 : 2 ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using h2S)
  have hKS_le : K * S ≤ X.size := Nat.div_mul_le_self X.size S
  have hlt_rem : X.size < (K + 1) * S := by
    calc X.size < S * (K + 1) := Nat.lt_mul_div_succ X.size (by omega)
      _ = (K + 1) * S := by ring
  have hblocks_eq : splitIntervalBySize X S =
      (List.range K).map (fun idx =>
        if idx + 1 < K then ⟨X.lo + idx * S, X.lo + (idx + 1) * S - 1⟩
        else ⟨X.lo + idx * S, X.hi⟩) := by
    simp [splitIntervalBySize, hnot, K]
  have hlen : (splitIntervalBySize X S).length = K := by
    rw [hblocks_eq, List.length_map, List.length_range]
  refine ⟨hlen, by omega, ?_, ?_⟩
  · intro Q hQ
    rw [hblocks_eq, List.mem_map] at hQ
    obtain ⟨idx, hidx, rfl⟩ := hQ
    rw [List.mem_range] at hidx
    by_cases hlast : idx + 1 < K
    · simp only [hlast, ↓reduceIte]
      have hstep : idx * S + S = (idx + 1) * S := by ring
      have hmul : (idx + 1) * S ≤ K * S := Nat.mul_le_mul_right S (by omega)
      have hlo_le : X.lo + idx * S ≤ X.lo + (idx + 1) * S - 1 := by omega
      have hsz : (⟨X.lo + idx * S, X.lo + (idx + 1) * S - 1⟩ : IntervalBlock).size = S := by
        simp only [IntervalBlock.size, hlo_le, ↓reduceIte]; omega
      exact ⟨by omega, hlo_le, by omega, by omega, by omega⟩
    · simp only [hlast, ↓reduceIte]
      have hidx_eq : idx = K - 1 := by omega
      subst hidx_eq
      have h1 : (K - 1) * S + S = K * S := by
        calc (K - 1) * S + S = (K - 1 + 1) * S := by ring
          _ = K * S := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : K * S + S = (K + 1) * S := by ring
      have hlo_le : X.lo + (K - 1) * S ≤ X.hi := by omega
      have hsz : (⟨X.lo + (K - 1) * S, X.hi⟩ : IntervalBlock).size =
          X.hi - (X.lo + (K - 1) * S) + 1 := by
        simp only [IntervalBlock.size, hlo_le, ↓reduceIte]
      exact ⟨by omega, hlo_le, le_rfl, by omega, by omega⟩
  · intro idx hidx
    rw [hlen] at hidx
    rw [hblocks_eq, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.elim_some, hidx, ↓reduceIte]
    have hstep : idx * S + S = (idx + 1) * S := by ring
    have hlo_le : X.lo + idx * S ≤ X.lo + (idx + 1) * S - 1 := by omega
    simp only [IntervalBlock.size, hlo_le, ↓reduceIte]
    omega

private theorem consecutiveBlocks_of_getElem :
    ∀ l : List IntervalBlock,
      (∀ (i : ℕ) (hi : i + 1 < l.length),
        (l[i]'(by omega)).hi + 1 = (l[i + 1]'hi).lo) →
      ConsecutiveBlocks l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    refine ⟨h 0 (by simp), consecutiveBlocks_of_getElem (b :: rest) ?_⟩
    intro i hi
    have hstep := h (i + 1) (by simpa [List.length_cons] using Nat.add_lt_add_right hi 1)
    simpa [List.getElem_cons_succ] using hstep

private theorem splitIntervalBySize_contiguous (P S : ℕ) (hP : 1 ≤ P)
    (hS : 1 ≤ S) (h2S : 2 * S ≤ P) :
    IsContiguousBlockPartition P (splitIntervalBySize ⟨1, P⟩ S) := by
  have hXsz : (⟨1, P⟩ : IntervalBlock).size = P := by simp [IntervalBlock.size, hP]
  have hprops := splitIntervalBySize_props ⟨1, P⟩ S hS le_rfl (by simpa [hXsz] using h2S)
  have hnot : ¬ (S = 0 ∨ P < 2 * S) := by omega
  set K := P / S
  have hK2 : 2 ≤ K := by
    calc 2 ≤ (splitIntervalBySize ⟨1, P⟩ S).length := hprops.2.1
      _ = K := by rw [hprops.1, hXsz]
  have hblocks_eq : splitIntervalBySize ⟨1, P⟩ S =
      (List.range K).map (fun idx =>
        if idx + 1 < K then ⟨1 + idx * S, 1 + (idx + 1) * S - 1⟩
        else ⟨1 + idx * S, P⟩) := by
    simp only [splitIntervalBySize, hXsz, hnot, ↓reduceIte, K]
  refine ⟨fun Q hQ => ?_, ?_, ?_⟩
  · have := hprops.2.2.1 Q hQ
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  · rw [hblocks_eq]
    apply consecutiveBlocks_of_getElem
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, hi, ↓reduceIte]
    split_ifs <;> dsimp only <;> omega
  · have hhead : (splitIntervalBySize ⟨1, P⟩ S).head? =
        some (if 0 + 1 < K then ⟨1 + 0 * S, 1 + (0 + 1) * S - 1⟩ else ⟨1 + 0 * S, P⟩) := by
      rw [hblocks_eq, List.head?_map]
      rw [show K = (K - 1) + 1 by omega, List.range_succ_eq_map]
      simp
    have hlast : (splitIntervalBySize ⟨1, P⟩ S).getLast? =
        some (if (K - 1) + 1 < K then ⟨1 + (K - 1) * S, 1 + ((K - 1) + 1) * S - 1⟩
              else ⟨1 + (K - 1) * S, P⟩) := by
      rw [hblocks_eq, List.getLast?_map]
      have hrg : (List.range K).getLast? = some (K - 1) := by
        rw [show K = (K - 1) + 1 by omega, List.range_succ,
          List.getLast?_append_of_ne_nil _ (by simp)]
        simp
      rw [hrg]
      rfl
    rw [hhead, hlast]
    have hnot_last : ¬ (K - 1 + 1 < K) := by omega
    simp only [hnot_last, ↓reduceIte, and_true]
    split_ifs <;> simp

private theorem leaf_sizes_lt_two_scaleS (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) :
    ∀ Q ∈ scaleTreePartitionChain T P M (Fin.last M), Q.size < 2 * scaleS T P M := by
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
      have hS100 : 100 ≤ scaleS T P (k + 1) :=
        (Solution.V3Bridge.obs_5_3_scale_floor P r M T hValid (k + 1) (by omega) hk).2.2.2.1
      have h2S : 2 * scaleS T P (k + 1) ≤ Y.size := le_trans (hValid.2.2 ⟨k, hk⟩) hYsz
      have hpr := (splitIntervalBySize_props Y (scaleS T P (k + 1)) (by omega) hYlo h2S).2.2.1 X hXY
      exact ⟨le_trans hYlo hpr.1, hpr.2.2.2.1, Or.inr hpr.2.2.2.2⟩
  intro Q hQ
  have hM1 : 1 ≤ M := hValid.2.1.2.1
  rcases (hChain M le_rfl Q hQ).2.2 with h0 | hlt
  · omega
  · exact hlt

private theorem w_lt_pow6_of_empty (B w : ℕ) (hB : 2 ^ 36 ≤ B)
    (hbd : w < 16 * B * (alpha0 w + 1) ^ 2) : w < B ^ 6 := by
  by_cases hw : w < 2 ^ 216
  · have : 2 ^ 216 = (2 ^ 36) ^ 6 := by norm_num
    exact lt_of_lt_of_le hw (by rw [this]; exact Nat.pow_le_pow_left hB 6)
  · have hwge : 2 ^ 216 ≤ w := by omega
    have hlog := (Solution.Ackermann.lem_A_1_ack_basic.1.2.2.2.2.2.2.1 w (by omega)).1
    have hc_le : 216 ≤ Nat.clog 2 w := by
      have : 216 = Nat.clog 2 (2 ^ 216) := by rw [Nat.clog_pow 2 216 (by norm_num)]
      rw [this]; exact Nat.clog_mono_right 2 hwge
    have hpow_w : 2 ^ (Nat.clog 2 w - 1) < w := by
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
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
        rw [hpow2]
        exact le_trans hk1 (Nat.mul_le_mul_left 2 ih)
    have ha12 : (alpha0 w + 1) ^ 12 < w :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right hlog 1) 12)
        (lt_of_le_of_lt (h_aux (Nat.clog 2 w) hc_le) hpow_w)
    have h6 : w ^ 6 < (16 * B) ^ 6 * ((alpha0 w + 1) ^ 2) ^ 6 := by
      rw [← mul_pow]
      exact Nat.pow_lt_pow_left (by simpa [mul_assoc] using hbd) (by norm_num)
    have h6' : ((alpha0 w + 1) ^ 2) ^ 6 < w := by rwa [← pow_mul]
    have hw5 : w ^ 5 < (16 * B) ^ 6 := by
      have htot : w ^ 5 * w < (16 * B) ^ 6 * w := by
        calc w ^ 5 * w = w ^ 6 := by ring
          _ < (16 * B) ^ 6 * ((alpha0 w + 1) ^ 2) ^ 6 := h6
          _ < (16 * B) ^ 6 * w := Nat.mul_lt_mul_of_pos_left h6' (by positivity)
      exact Nat.lt_of_mul_lt_mul_right htot
    have h16B : (16 * B) ^ 6 ≤ (B ^ 6) ^ 5 := by
      have h16_le_B : 16 ≤ B := le_trans (by decide : 16 ≤ 2 ^ 36) hB
      have h16 : 16 ^ 6 ≤ B ^ 24 :=
        le_trans (Nat.pow_le_pow_left h16_le_B 6)
          (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ 24))
      calc (16 * B) ^ 6 = 16 ^ 6 * B ^ 6 := by ring
        _ ≤ B ^ 24 * B ^ 6 := Nat.mul_le_mul_right _ h16
        _ = (B ^ 6) ^ 5 := by ring
    exact lt_of_pow_lt_pow_left₀ 5 (Nat.zero_le _) (lt_of_lt_of_le hw5 h16B)

private theorem pathWeight_append_singleton (addr : List ℕ) (c : ℕ) :
    pathWeight (addr ++ [c]) = 4 * c ^ 2 * pathWeight addr := by
  simp only [pathWeight, List.foldl_append, List.foldl_cons, List.foldl_nil]
  ring

private theorem buildCallTrace_invariants (r P : ℕ) (hr : 1 ≤ r) :
    ∀ (addr : List ℕ) (q W S_in : ℕ),
      BuildCallTrace r P addr q W S_in →
      W = pathWeight addr ∧ q + addr.length = r ∧ 1 ≤ q ∧ q ≤ r := by
  intro addr q W S_in h
  induction h with
  | root =>
    exact ⟨by simp [pathWeight], by simp, hr, le_rfl⟩
  | child addr q' W S_in M_in c S_c _ _ ih =>
    obtain ⟨hW, hlen, _, hqle⟩ := ih
    refine ⟨?_, ?_, by omega, by omega⟩
    · rw [pathWeight_append_singleton, hW]
    · simp only [List.length_append, List.length_singleton]; omega

private theorem internalAddrChildren_all_leaves (c₀ : ℕ) (xs : List ScaleTree)
    (hxs : ∀ t ∈ xs, ∃ s : ℕ, t = ScaleTree.leaf s) :
    ScaleTree.internalAddrChildren c₀ xs = [] := by
  induction xs generalizing c₀ with
  | nil => rfl
  | cons ch rs ih =>
    obtain ⟨s, rfl⟩ := hxs ch List.mem_cons_self
    simp only [ScaleTree.internalAddrChildren, ScaleTree.internalAddrList, List.map_nil,
      List.nil_append]
    exact ih (c₀ + 1) (fun t ht => hxs t (List.mem_cons_of_mem _ ht))

private theorem mem_internalAddrChildren (c₀ : ℕ) (xs : List ScaleTree) (ν : List ℕ)
    (hν : ν ∈ ScaleTree.internalAddrChildren c₀ xs) :
    ∃ (i : ℕ) (ch : ScaleTree),
      xs[i]? = some ch ∧ ∃ ν' ∈ ch.internalAddrList, ν = (c₀ + i) :: ν' := by
  induction xs generalizing c₀ with
  | nil => simp [ScaleTree.internalAddrChildren] at hν
  | cons ch rs ih =>
    simp only [ScaleTree.internalAddrChildren, List.mem_append, List.mem_map] at hν
    rcases hν with ⟨ν', hν', rfl⟩ | htl
    · exact ⟨0, ch, by simp, ν', hν', by simp⟩
    · obtain ⟨i, ch', hget, ν', hν', rfl⟩ := ih (c₀ + 1) htl
      exact ⟨i + 1, ch', by simpa using hget, ν', hν', by rw [show c₀ + 1 + i = c₀ + (i + 1) by omega]⟩

private theorem buildScaleBaseLoop_internalAddrList (W c S_curr M_curr : ℕ) (acc : List ScaleTree)
    (hacc : ∀ t ∈ acc, ∃ s : ℕ, t = ScaleTree.leaf s) :
    ∀ T S_out M_out,
      buildScaleBaseLoop W c S_curr M_curr acc = (some T, S_out, M_out) →
      T.internalAddrList = [[]] := by
  induction S_curr using Nat.strongRecOn generalizing c M_curr acc with
  | ind S_curr ih =>
    intro T S_out M_out hres
    unfold buildScaleBaseLoop at hres
    dsimp only at hres
    split_ifs at hres with h
    · have hlt : 4 * c ^ 2 * W * (alpha0 (2 * S_curr) + 1) ^ 2 < S_curr := by omega
      have hacc' : ∀ t ∈ acc ++ [ScaleTree.leaf (M_curr + 1)],
          ∃ s : ℕ, t = ScaleTree.leaf s := by
        intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · exact hacc t h1
        · simp at h2; exact ⟨M_curr + 1, h2⟩
      exact ih _ hlt (c + 1) (M_curr + 1) _ hacc' T S_out M_out hres
    · cases acc with
      | nil => simp at hres
      | cons a rest =>
        simp only [Prod.mk.injEq, Option.some.injEq] at hres
        obtain ⟨rfl, _, _⟩ := hres
        simp only [ScaleTree.internalAddrList,
          internalAddrChildren_all_leaves 1 (a :: rest) hacc]

private theorem buildScaleInternalLoop_trace (r P q' W : ℕ) (addr : List ℕ)
    (hroot_trace : ∃ S₀, BuildCallTrace r P addr (q' + 2) W S₀)
    (hrec : ∀ (addr' : List ℕ) (W' S_in' M_in' : ℕ) (T' : ScaleTree) (S_out' M_out' : ℕ),
      BuildCallTrace r P addr' (q' + 1) W' S_in' →
      buildScaleTreeAtQ (q' + 1) W' S_in' M_in' = (some T', S_out', M_out') →
      ∀ ν ∈ T'.internalAddrList, ∃ q'' W'' S'', BuildCallTrace r P (addr' ++ ν) q'' W'' S'') :
    ∀ (len S_curr M_curr : ℕ) (acc : List ScaleTree),
      (∀ c' S', BuildInternalLoopStep q' W S_curr M_curr (List.range' (acc.length + 1) len) c' S' →
        BuildCallTrace r P (addr ++ [c']) (q' + 1) (4 * c' ^ 2 * W) S') →
      (∀ (i : ℕ) (ch : ScaleTree), acc[i]? = some ch →
        ∀ ν ∈ ch.internalAddrList,
          ∃ q'' W'' S'', BuildCallTrace r P (addr ++ ((i + 1) :: ν)) q'' W'' S'') →
      ∀ T S_out M_out,
        buildScaleInternalLoop (buildScaleTreeAtQ (q' + 1)) W S_curr M_curr acc
          (List.range' (acc.length + 1) len) = (some T, S_out, M_out) →
        ∀ ν ∈ T.internalAddrList,
          ∃ q'' W'' S'', BuildCallTrace r P (addr ++ ν) q'' W'' S'' := by
  intro len
  induction len with
  | zero =>
    intro S_curr M_curr acc _ hacc T S_out M_out hres ν hν
    simp only [List.range'_zero, buildScaleInternalLoop] at hres
    cases acc with
    | nil => simp at hres
    | cons a rest =>
      simp only [Prod.mk.injEq, Option.some.injEq] at hres
      obtain ⟨rfl, _, _⟩ := hres
      simp only [ScaleTree.internalAddrList, List.mem_cons] at hν
      rcases hν with rfl | htl
      · obtain ⟨S₀, hS₀⟩ := hroot_trace
        exact ⟨q' + 2, W, S₀, by simpa using hS₀⟩
      · obtain ⟨i, ch, hget, ν', hν', rfl⟩ := mem_internalAddrChildren 1 (a :: rest) ν htl
        simpa [Nat.add_comm] using hacc i ch hget ν' hν'
  | succ len' ih =>
    intro S_curr M_curr acc hstep hacc T S_out M_out hres ν hν
    set c := acc.length + 1
    have hrg : List.range' c (len' + 1) = c :: List.range' (c + 1) len' :=
      List.range'_succ
    rw [hrg] at hres hstep
    simp only [buildScaleInternalLoop] at hres
    rcases hc : buildScaleTreeAtQ (q' + 1) (4 * c ^ 2 * W) S_curr M_curr with
      ⟨child?, S_next, M_next⟩
    rw [hc] at hres
    cases child? with
    | none =>
      cases acc with
      | nil => simp at hres
      | cons a rest =>
        simp only [Prod.mk.injEq, Option.some.injEq] at hres
        obtain ⟨rfl, _, _⟩ := hres
        simp only [ScaleTree.internalAddrList, List.mem_cons] at hν
        rcases hν with rfl | htl
        · obtain ⟨S₀, hS₀⟩ := hroot_trace
          exact ⟨q' + 2, W, S₀, by simpa using hS₀⟩
        · obtain ⟨i, ch, hget, ν', hν', rfl⟩ := mem_internalAddrChildren 1 (a :: rest) ν htl
          simpa [Nat.add_comm] using hacc i ch hget ν' hν'
    | some child =>
      have hchild_trace : BuildCallTrace r P (addr ++ [c]) (q' + 1) (4 * c ^ 2 * W) S_curr :=
        hstep c S_curr (BuildInternalLoopStep.here S_curr M_curr c _)
      have hlen_eq : (acc ++ [child]).length + 1 = c + 1 := by simp [c]
      have hstep' : ∀ c' S',
          BuildInternalLoopStep q' W S_next M_next
            (List.range' ((acc ++ [child]).length + 1) len') c' S' →
          BuildCallTrace r P (addr ++ [c']) (q' + 1) (4 * c' ^ 2 * W) S' := by
        intro c' S' hs
        rw [hlen_eq] at hs
        exact hstep c' S' (BuildInternalLoopStep.next S_curr M_curr c _ child S_next M_next c' S' hc hs)
      have hacc' : ∀ (i : ℕ) (ch : ScaleTree), (acc ++ [child])[i]? = some ch →
          ∀ ν' ∈ ch.internalAddrList,
            ∃ q'' W'' S'', BuildCallTrace r P (addr ++ ((i + 1) :: ν')) q'' W'' S'' := by
        intro i ch hget ν' hν'
        by_cases hilt : i < acc.length
        · rw [List.getElem?_append_left hilt] at hget
          exact hacc i ch hget ν' hν'
        · rw [List.getElem?_append_right (by omega)] at hget
          have hieq : i = acc.length := by
            by_contra hne
            have hge : 1 ≤ i - acc.length := by omega
            simp [List.getElem?_eq_none (by simpa using hge : ([child] : List ScaleTree).length ≤ i - acc.length)] at hget
          subst hieq
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simpa [c, List.append_assoc] using
            hrec (addr ++ [c]) (4 * c ^ 2 * W) S_curr M_curr child S_next M_next
              hchild_trace hc ν' hν'
      rw [← hlen_eq] at hres
      exact ih S_next M_next (acc ++ [child]) hstep' hacc' T S_out M_out hres ν hν

private theorem buildScaleTreeAtQ_internalAddrList_trace (r P : ℕ) :
    ∀ (q : ℕ) (addr : List ℕ) (W S_in M_in : ℕ) (T : ScaleTree) (S_out M_out : ℕ),
      BuildCallTrace r P addr q W S_in →
      buildScaleTreeAtQ q W S_in M_in = (some T, S_out, M_out) →
      ∀ ν ∈ T.internalAddrList,
        ∃ q' W' S' : ℕ, BuildCallTrace r P (addr ++ ν) q' W' S' := by
  intro q
  induction q with
  | zero =>
    intro _ _ _ _ _ _ _ _ h; simp [buildScaleTreeAtQ] at h
  | succ q ih =>
    cases q with
    | zero =>
      intro addr W S_in M_in T S_out M_out htrace hres ν hν
      have hlist := buildScaleBaseLoop_internalAddrList W 1 S_in M_in [] (by simp) T S_out M_out hres
      rw [hlist, List.mem_singleton] at hν
      subst hν
      exact ⟨1, W, S_in, by simpa using htrace⟩
    | succ q' =>
      intro addr W S_in M_in T S_out M_out htrace hres ν hν
      simp only [buildScaleTreeAtQ] at hres
      exact buildScaleInternalLoop_trace r P q' W addr ⟨S_in, htrace⟩ ih
        (2 * alphaHierarchy (q' + 2) S_in) S_in M_in []
        (fun c' S' hs => BuildCallTrace.child addr q' W S_in M_in c' S' htrace hs)
        (fun _ _ hget => by simp at hget)
        T S_out M_out hres ν hν

/-! ## 3. Observation 6.2 & Theorem 6.1 (`v4` with `T.height = r` and `BuildCallTrace`) -/

/-- **Observation 6.2 (`obs:build-valid`, v4)**: every recursive call in `BuildCallTrace` carries
`W = pathWeight addr`, and when `buildScaleTreeRoot r P` succeeds it produces a valid scale tree
of exact height `T.height = r` whose every internal address appears in `BuildCallTrace`. -/
theorem obs_6_2_build_valid_v4 (r P : ℕ) (hr : 1 ≤ r) (hP : 1 ≤ P) :
    (∀ (addr : List ℕ) (q W S_in : ℕ),
      BuildCallTrace r P addr q W S_in →
      W = pathWeight addr ∧ q + addr.length = r ∧ 1 ≤ q ∧ q ≤ r) ∧
    match buildScaleTreeRoot r P with
    | (none, S_out, M) =>
      M = 0 ∧ S_out = P ∧ (buildScaleTree r 0 1 P).1 = none
    | (some T, S_out, M) =>
      1 ≤ M ∧ M ≤ Nat.log 2 P ∧
      ValidScaleTree P r M T ∧
      T.height = r ∧
      scaleS T P M = S_out ∧
      S_out = (buildScaleTree r 0 1 P).2 ∧
      (∀ entry ∈ T.leafEntries, entry.2.length = r) ∧
      (∀ ℓ ∈ Finset.Icc 1 M,
        16 ≤ scaleS T P ℓ ∧ 2 * scaleS T P ℓ ≤ scaleS T P (ℓ - 1)) ∧
      (∀ ν ∈ internalAddrs T,
        ∃ q W S_in : ℕ, BuildCallTrace r P ν q W S_in ∧ W = pathWeight ν) := by
  have hinv := buildCallTrace_invariants r P hr
  refine ⟨hinv, ?_⟩
  have hv3 := Solution.V3Bridge.obs_6_2_build_valid r P hr hP
  rcases hres : buildScaleTreeRoot r P with ⟨τ?, S_out, M⟩
  rw [hres] at hv3
  cases τ? with
  | none => exact hv3
  | some T =>
    obtain ⟨hM1, hMlog, hValid, hSM, hSout, hdepth, hfloors⟩ := hv3
    have hht : T.height = r := scaleTree_height_eq_of_uniform P r M T hValid hdepth
    have hcall : buildScaleTreeAtQ r 1 P 0 = (some T, S_out, M) := by
      have hr0 : 0 < r := by omega
      simpa [buildScaleTreeRoot, buildScaleTreeCall, hr0] using hres
    have haddrs : ∀ ν ∈ internalAddrs T,
        ∃ q W S_in : ℕ, BuildCallTrace r P ν q W S_in ∧ W = pathWeight ν := by
      intro ν hν
      have hmem : ν ∈ T.internalAddrList := List.mem_toFinset.mp hν
      obtain ⟨q, W, S_in, ht⟩ :=
        buildScaleTreeAtQ_internalAddrList_trace r P r [] 1 P 0 T S_out M
          BuildCallTrace.root hcall ν hmem
      simp only [List.nil_append] at ht
      exact ⟨q, W, S_in, ht, (hinv ν q W S_in ht).1⟩
    exact ⟨hM1, hMlog, hValid, hht, hSM, hSout, hdepth, hfloors, haddrs⟩

/-- **Theorem 6.1 (`thm:mod4-contraction`, v4)**: height-`r` contraction theorem with exact
`T.height = r` and explicit `2 * scaleS T P M ≤ bound` in all three branches. -/
theorem thm_6_1_mod4_contraction_v4 :
    ∀ P r : ℕ, 1 ≤ P → 1 ≤ r →
      let bound := (max (alphaHierarchy r P) (2 ^ (36 ^ r))) ^ (6 ^ r)
      (2 * P < bound ∨
        ∃ (M : ℕ) (T : ScaleTree), ValidScaleTree P r M T ∧
          T.height = r ∧
          2 * scaleS T P M ≤ bound ∧
          ∀ Q ∈ scaleTreePartitionChain T P M (Fin.last M), Q.size < bound) ∧
      (r = alphaOmega P →
        P < 2 ^ (216 ^ r) ∨
        ∃ (M : ℕ) (T : ScaleTree), ValidScaleTree P r M T ∧
          T.height = r ∧
          2 * scaleS T P M ≤ 2 ^ (216 ^ r) ∧
          ∀ Q ∈ scaleTreePartitionChain T P M (Fin.last M), Q.size < 2 ^ (216 ^ r)) ∧
      (r = 1 →
        2 * P < (max (alphaHierarchy 1 P) (2 ^ 36)) ^ 6 ∨
        ∃ (M : ℕ) (T : ScaleTree), ValidScaleTree P 1 M T ∧
          T.height = 1 ∧
          2 * scaleS T P M ≤ (max (alphaHierarchy 1 P) (2 ^ 36)) ^ 6 ∧
          ∀ Q ∈ scaleTreePartitionChain T P M (Fin.last M),
            Q.size < (max (alphaHierarchy 1 P) (2 ^ 36)) ^ 6) := by
  intro P r hP hr
  have h61 := Solution.Contraction.lem_6_1_build_scale_tree_of_deps
    Solution.Ackermann.lem_A_1_ack_basic r P hr hP
  have hobs := (obs_6_2_build_valid_v4 r P hr hP).2
  let bound := (max (alphaHierarchy r P) (2 ^ (36 ^ r))) ^ (6 ^ r)
  have hmain : 2 * P < bound ∨
      ∃ (M : ℕ) (T : ScaleTree), ValidScaleTree P r M T ∧
        T.height = r ∧
        2 * scaleS T P M ≤ bound ∧
        ∀ Q ∈ scaleTreePartitionChain T P M (Fin.last M), Q.size < bound := by
    rcases hres : buildScaleTreeRoot r P with ⟨τ?, S_out, M⟩
    rw [hres] at hobs
    cases τ? with
    | none =>
      left
      obtain ⟨_, _, hNone⟩ := hobs
      have hEmpty := (h61.1 0 1 P hr (by omega) hP hNone).2
      rw [Nat.sub_zero] at hEmpty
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
      have h6lt : 2 * P < (2 ^ (36 ^ r)) ^ 6 := w_lt_pow6_of_empty (2 ^ (36 ^ r)) (2 * P) hB hlt
      exact lt_of_lt_of_le h6lt (le_trans
        (Nat.pow_le_pow_right (by positivity) (Nat.le_self_pow (by omega) 6))
        (Nat.pow_le_pow_left (le_max_right _ _) (6 ^ r)))
    | some T =>
      right
      obtain ⟨_, _, hValid, hht, hSM, hSout, _, _, _⟩ := hobs
      have h2S := (h61.2.1 0 1 P hr (by omega) hP).2.2
      rw [Nat.sub_zero, ← hSout, ← hSM] at h2S
      have hmax_eq : max 1 (max (alphaHierarchy r P) (2 ^ (36 ^ r))) =
          max (alphaHierarchy r P) (2 ^ (36 ^ r)) :=
        max_eq_right (le_trans (Nat.one_le_pow _ _ (by norm_num)) (le_max_right _ _))
      rw [hmax_eq] at h2S
      exact ⟨M, T, hValid, hht, h2S, fun Q hQ =>
        lt_of_lt_of_le (leaf_sizes_lt_two_scaleS P r M T hValid Q hQ) h2S⟩
  have h216 : (2 ^ (36 ^ r)) ^ (6 ^ r) = 2 ^ (216 ^ r) := by
    rw [← pow_mul, ← mul_pow]; norm_num
  refine ⟨hmain, ?_, ?_⟩
  · intro hreq
    have hal : alphaHierarchy r P ≤ 2 := by
      have hne : {r' : ℕ | 1 ≤ r' ∧ alphaHierarchy r' P ≤ 2}.Nonempty := by
        obtain ⟨_, ⟨htower, hstrict, _, _, _, hiff, _, _, _⟩, _⟩ :=
          Solution.Ackermann.lem_A_1_ack_basic
        have hgrow : ∀ t : ℕ, t + 1 ≤ ackTower (t + 1) 2 := by
          intro t
          induction t with
          | zero =>
            exact le_trans (by decide : 1 ≤ 2 ^ 2) (htower 1 2 (by omega))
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
        simpa [Nat.sub_add_cancel hP] using hgrow (P - 1)
      rw [hreq]
      exact (Nat.sInf_mem hne).2
    have hmax : max (alphaHierarchy r P) (2 ^ (36 ^ r)) = 2 ^ (36 ^ r) :=
      max_eq_right (le_trans hal (by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (36 ^ r) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by norm_num))))
    have hbound_eq : bound = 2 ^ (216 ^ r) := by dsimp only [bound]; rw [hmax, h216]
    rcases hmain with hlt | ⟨M, T, hValid, hht, h2S, hleaf⟩
    · left; rw [hbound_eq] at hlt; omega
    · right; rw [hbound_eq] at h2S hleaf; exact ⟨M, T, hValid, hht, h2S, hleaf⟩
  · intro hr1
    subst hr1
    have hbe : bound = (max (alphaHierarchy 1 P) (2 ^ 36)) ^ 6 := by simp [bound]
    rcases hmain with hlt | ⟨M, T, hValid, hht, h2S, hleaf⟩
    · left; rwa [← hbe]
    · right; exact ⟨M, T, hValid, hht, hbe ▸ h2S, fun Q hQ => hbe ▸ hleaf Q hQ⟩

/-! ## 4. Section 2 Warm-Up: Trivial Bound, Lemma 2.1, and Proposition 2.2 -/

private theorem singleton_scaleTree_isScale : IsScaleTree 1 1 (.internal [.leaf 1]) := by
  refine ⟨le_rfl, le_rfl, by simp [ScaleTree.AllInternalNonempty], by decide, ?_⟩
  intro e he
  simp [ScaleTree.leafEntries, ScaleTree.leafEntriesChildren] at he
  rcases he with ⟨rfl, rfl⟩; norm_num

private theorem singleton_scaleTree_valid_of_fit (P : ℕ) (hP : 1 ≤ P)
    (hfit : 2 * (4 * (alpha0 (2 * P) + 1) ^ 2) ≤ P) :
    ValidScaleTree P 1 1 (.internal [.leaf 1]) := by
  refine ⟨hP, singleton_scaleTree_isScale, ?_⟩
  intro ℓ
  fin_cases ℓ
  have hlw : leafWeight (.internal [.leaf 1]) 1 = 4 := by decide
  change 2 * (leafWeight (.internal [.leaf 1]) 1 * (alpha0 (2 * P) + 1) ^ 2) ≤ P
  rwa [hlw]

/-- **Lemma 2.1 (`lem:one-scale`)**, parameterized by any `IsPassBoundConst c₀`. -/
theorem lem_2_1_one_scale_of_pass {c₀ : ℝ} (hc₀ : IsPassBoundConst c₀)
    (P : ℕ) (hP : 1 ≤ P) (proc : FoldedPopProcess P)
    (hfit : 2 * (4 * (alpha0 (2 * P) + 1) ^ 2) ≤ P) :
    let i := alpha0 (2 * P) + 1
    let N := 4 * i ^ 2
    let blocks := splitIntervalBySize ⟨1, P⟩ N
    IsContiguousBlockPartition P blocks ∧
    (∀ Q ∈ blocks, N ≤ Q.size ∧ Q.size < 2 * N) ∧
    (∀ idx : ℕ, idx + 1 < blocks.length → (blocks[idx]?).elim True (fun Q => Q.size = N)) ∧
    (blocks.map IntervalBlock.size).sum = P ∧
    ∃ subProcs : (Q : IntervalBlock) → Q ∈ blocks → FoldedPopProcess Q.size,
      (proc.J : ℝ) ≤
        c₀ * (P : ℝ) +
          ((blocks.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum : ℝ) := by
  dsimp only
  set i := alpha0 (2 * P) + 1
  set N := 4 * i ^ 2
  have hN1 : 1 ≤ N := by
    have : 1 ≤ i ^ 2 := Nat.one_le_pow 2 i (by omega)
    omega
  have hValid := singleton_scaleTree_valid_of_fit P hP hfit
  have hlw : leafWeight (.internal [.leaf 1]) 1 = 4 := by decide
  have hS1 : scaleS (.internal [.leaf 1]) P 1 = N := by simp [scaleS, hlw, N, i]
  have hPne : P ≠ 0 := by omega
  have hleaves_eq :
      scaleTreePartitionChain (.internal [.leaf 1]) P 1 (Fin.last 1) =
        splitIntervalBySize ⟨1, P⟩ N := by
    simp [scaleTreePartitionChain, scaleTreePartitionLevel, hPne, hS1]
  have hpass := hc₀.2 P hP proc 1 1 (.internal [.leaf 1]) hValid
  rw [hleaves_eq] at hpass
  obtain ⟨_, hsum, subProcs, hJ⟩ := hpass
  have hXsz : (⟨1, P⟩ : IntervalBlock).size = P := by simp [IntervalBlock.size, hP]
  have hprops := splitIntervalBySize_props ⟨1, P⟩ N hN1 le_rfl (by simpa [hXsz] using hfit)
  refine ⟨splitIntervalBySize_contiguous P N hP hN1 hfit,
    fun Q hQ => ⟨(hprops.2.2.1 Q hQ).2.2.2.1, (hprops.2.2.1 Q hQ).2.2.2.2⟩,
    hprops.2.2.2, hsum, subProcs, ?_⟩
  simpa using hJ

/-- **Lemma 2.1 (`lem:one-scale`)** instantiated with `V3Bridge.mod3_pass_witness`. -/
theorem lem_2_1_one_scale_fp :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
        2 * (4 * (alpha0 (2 * P) + 1) ^ 2) ≤ P →
        let i := alpha0 (2 * P) + 1
        let N := 4 * i ^ 2
        let blocks := splitIntervalBySize ⟨1, P⟩ N
        IsContiguousBlockPartition P blocks ∧
        (∀ Q ∈ blocks, N ≤ Q.size ∧ Q.size < 2 * N) ∧
        (∀ idx : ℕ, idx + 1 < blocks.length → (blocks[idx]?).elim True (fun Q => Q.size = N)) ∧
        (blocks.map IntervalBlock.size).sum = P ∧
        ∃ subProcs : (Q : IntervalBlock) → Q ∈ blocks → FoldedPopProcess Q.size,
          (proc.J : ℝ) ≤
            c₀ * (P : ℝ) +
              ((blocks.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hPass⟩ := Solution.V3Bridge.mod3_pass_witness
  have hIs : IsPassBoundConst c₀ := ⟨hc₀_pos, fun P hP proc => (hPass P hP proc).1⟩
  exact ⟨c₀, hc₀_pos, fun P hP proc hfit => lem_2_1_one_scale_of_pass hIs P hP proc hfit⟩

private theorem mem_of_mem_keyFinset {t : BinaryTree ℕ} {x : ℕ} (hx : x ∈ keyFinset t) :
    x ∈ t := by
  induction t with
  | nil => simp [keyFinset] at hx
  | node k l r ihl ihr =>
    simp only [keyFinset, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hl | hr
    · exact .here
    · exact .left (ihl hl)
    · exact .right (ihr hr)

private theorem leftSpine_length_le_keyFinset_card {t : BinaryTree ℕ} (ht : t.IsBST) :
    (leftSpine t).length ≤ (keyFinset t).card := by
  induction t with
  | nil => simp [leftSpine, keyFinset]
  | node k l r ihl _ =>
    simp only [leftSpine, List.length_append, List.length_singleton, keyFinset]
    have hk_not_l : k ∉ keyFinset l := fun hmem =>
      lt_irrefl k (BinaryTree.lt_of_IsBST_left l k r ht (mem_of_mem_keyFinset hmem))
    have hsub : insert k (keyFinset l) ⊆ insert k (keyFinset l ∪ keyFinset r) :=
      Finset.insert_subset_insert k Finset.subset_union_left
    have hcard : (keyFinset l).card + 1 ≤ (insert k (keyFinset l ∪ keyFinset r)).card := by
      calc (keyFinset l).card + 1 = (insert k (keyFinset l)).card :=
            (Finset.card_insert_of_notMem hk_not_l).symm
        _ ≤ (insert k (keyFinset l ∪ keyFinset r)).card := Finset.card_le_card hsub
    exact le_trans (Nat.add_le_add_right (ihl (BinaryTree.IsBST_left_of_IsBST ht)) 1) hcard

private theorem takeThrough_length_le {α : Type} [DecidableEq α] (l : List α) (b : α) :
    (takeThrough l b).length ≤ l.length := by
  induction l with
  | nil => simp [takeThrough]
  | cons x xs ih =>
    unfold takeThrough
    split_ifs
    · simp
    · simp; exact ih

private theorem collectFoldedPopRots_length_le (P : ℕ) :
    ∀ (rest : List FoldedOp) (idx : ℕ) (st : BinaryTree ℕ × Option ℕ),
      (∀ i < rest.length, (leftSpine ((rest.take i).foldl FoldedOp.step st).1).length ≤ P) →
      (collectFoldedPopRots idx st rest).length ≤
        (rest.filterMap (fun | .pop s => some s | _ => none)).length * ((P - 2) / 2)
  | [], _, _, _ => by simp [collectFoldedPopRots]
  | op :: rest, idx, st, hls => by
    simp only [collectFoldedPopRots, List.length_append]
    have htail : ∀ i < rest.length,
        (leftSpine ((rest.take i).foldl FoldedOp.step (op.step st)).1).length ≤ P := by
      intro i hi
      simpa [List.take_succ_cons, List.foldl_cons] using
        hls (i + 1) (Nat.succ_lt_succ hi)
    have hih := collectFoldedPopRots_length_le P rest (idx + 1) (op.step st) htail
    cases op with
    | push w => simpa [foldedPopRotsAt] using hih
    | shift => simpa [foldedPopRotsAt] using hih
    | upperRot u v => simpa [foldedPopRotsAt] using hih
    | pop s =>
      simp only [List.filterMap_cons, List.length_cons, Nat.succ_mul]
      have hst : (leftSpine st.1).length ≤ P := by simpa using hls 0 (Nat.zero_lt_succ _)
      have hhead : (foldedPopRotsAt idx st (.pop s)).length ≤ (P - 2) / 2 := by
        cases hb : st.2 with
        | none => simp [foldedPopRotsAt, hb]
        | some b =>
          simp only [foldedPopRotsAt, hb]
          have hsub : (takeThrough (leftSpine st.1) b).length ≤ P :=
            le_trans (takeThrough_length_le _ _) hst
          refine le_trans (List.length_filterMap_le _ _) ?_
          rw [List.length_range]
          exact Nat.div_le_div_right (by omega)
      omega

/-- Trivial quadratic bound from Section 2 (`main_v4.tex`, line 485): `J(H) < P^2 / 2`. -/
theorem folded_J_lt_sq_div_two (P : ℕ) (hP : 1 ≤ P) (proc : FoldedPopProcess P) :
    2 * proc.J < P * P := by
  have hlaw := (Solution.FoldedLaws.lem_3_6_folded_laws P hP proc).1.1
  have hls : ∀ i < proc.steps.length,
      (leftSpine ((proc.steps.take i).foldl FoldedOp.step (.nil, none)).1).length ≤ P := by
    intro i hi
    have ⟨hbst, hsub, _, _⟩ := hlaw i (le_of_lt hi)
    calc (leftSpine (proc.treeAt i)).length
        ≤ (keyFinset (proc.treeAt i)).card := leftSpine_length_le_keyFinset_card hbst
      _ ≤ (Finset.Icc 1 P).card := Finset.card_le_card hsub
      _ = P := by simp [Nat.card_Icc]
  have hlen := collectFoldedPopRots_length_le P proc.steps 0 (.nil, none) hls
  have hpop_eq :
      proc.steps.filterMap (fun | .pop s => some s | _ => none) = List.range' 1 P := by
    rw [← proc.hPopSeq]
    exact List.filterMap_congr fun op _ => by cases op <;> rfl
  have hpop : (proc.steps.filterMap (fun | .pop s => some s | _ => none)).length = P := by
    rw [hpop_eq, List.length_range']
  rw [hpop] at hlen
  have hJ_le : proc.J ≤ P * ((P - 2) / 2) :=
    le_trans (List.toFinset_card_le _) hlen
  have h2J : 2 * proc.J ≤ P * (P - 2) := by
    calc 2 * proc.J ≤ 2 * (P * ((P - 2) / 2)) := Nat.mul_le_mul_left 2 hJ_le
      _ = P * (2 * ((P - 2) / 2)) := by ring
      _ ≤ P * (P - 2) := Nat.mul_le_mul_left P (Nat.mul_div_le (P - 2) 2)
  exact lt_of_le_of_lt h2J (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

private noncomputable def starPlus (u : ℕ) : ℕ :=
  if u ≤ 4 then 1
  else if _h : alpha0 u + 1 < u then 1 + starPlus (alpha0 u + 1)
  else 1
termination_by u

private theorem alpha0_succ_lt (u : ℕ) (hu : 5 ≤ u) : alpha0 u + 1 < u := by
  have hlog := (Solution.Ackermann.lem_A_1_ack_basic.1.2.2.2.2.2.2.1 u (by omega)).1
  by_cases hu16 : u ≤ 16
  · have h3 : ackermann 3 1 = 16 := by decide
    have := Solution.V3Bridge.alpha0_le_of_le_ack u 3 (by omega) (by omega)
    omega
  · have hpow : ∀ n : ℕ, 17 ≤ n → n ≤ 2 ^ (n - 2) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']; omega
    have hclog := Nat.clog_mono_right 2 (hpow u (by omega))
    rw [Nat.clog_pow 2 (u - 2) (by norm_num)] at hclog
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
      have := ih (alpha0 u + 1) h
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
      rw [hstep, show 1 + alphaHierarchy 1 (alpha0 n) - 1 =
        (alphaHierarchy 1 (alpha0 n) - 1) + 1 by omega, Function.iterate_succ_apply]
      exact ih (alpha0 n) ha_lt

private theorem ackermann_row_mono_le (a b j : ℕ) (hj : 1 ≤ j) (hab : a ≤ b) :
    ackermann a j ≤ ackermann b j := by
  have hstep := Solution.Ackermann.lem_A_1_ack_basic.1.2.2.1
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · exact le_trans (ih h) (hstep (b + 1) j (by omega) hj).1
    · have : a = b + 1 := by omega
      subst this; exact le_rfl

private theorem singleton_fit_of_ge_200 (P : ℕ) (hP : 200 ≤ P) :
    2 * (4 * (alpha0 (2 * P) + 1) ^ 2) ≤ P := by
  by_cases hle : 2 * P ≤ ackermann 4 1
  · have ha4 : alpha0 (2 * P) ≤ 4 :=
      Solution.V3Bridge.alpha0_le_of_le_ack (2 * P) 4 (by omega) hle
    have : (alpha0 (2 * P) + 1) ^ 2 ≤ 25 := by nlinarith
    omega
  · have ha_ge5 : 5 ≤ alpha0 (2 * P) := by
      by_contra hlt
      have hspec := Solution.V3Bridge.alpha0_spec_le (2 * P)
      have hm := ackermann_row_mono_le (alpha0 (2 * P)) 4 1 (by omega) (by omega)
      omega
    set k := alpha0 (2 * P) - 1
    have hk4 : 4 ≤ k := by omega
    have hlt_2P : ackermann k 1 < 2 * P := by
      by_contra hge
      have := Solution.V3Bridge.alpha0_le_of_le_ack (2 * P) k (by omega) (by omega)
      omega
    have hpow : 2 ^ (2 ^ k) ≤ ackermann k 1 :=
      Solution.V3Bridge.ackermann_col1_ge_pow_pow k hk4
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
        exact lt_of_le_of_lt ht1
          (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left iht (by norm_num)) ht2)
    have hquad_k := hquad k hk4
    rw [show alpha0 (2 * P) + 1 = k + 2 by omega]
    omega

private theorem subProcs_sum_le (leaves : List IntervalBlock)
    (sub : (Q : IntervalBlock) → Q ∈ leaves → FoldedPopProcess Q.size) (k : ℝ)
    (hbd : ∀ Q (hQ : Q ∈ leaves), ((sub Q hQ).J : ℝ) ≤ k * (Q.size : ℝ)) :
    ((leaves.attach.map (fun ⟨Q, hQ⟩ => (sub Q hQ).J)).sum : ℝ) ≤
      k * ((leaves.map IntervalBlock.size).sum : ℝ) := by
  induction leaves with
  | nil => simp
  | cons A rs ihs =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Nat.cast_add]
    have hA := hbd A List.mem_cons_self
    have hrest := ihs (fun Q hQ => sub Q (List.mem_cons_of_mem A hQ))
      (fun Q hQ => hbd Q (List.mem_cons_of_mem A hQ))
    exact le_trans (add_le_add hA hrest) (le_of_eq (by ring))

private theorem alpha_star_of_pass_base {c₀ B_small : ℝ} (hc₀ : IsPassBoundConst c₀)
    (hsmall : ∀ (P : ℕ), 1 ≤ P → P < 200 → ∀ proc : FoldedPopProcess P,
      (proc.J : ℝ) ≤ B_small * (P : ℝ)) :
    ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
      (proc.J : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + B_small * (P : ℝ) := by
  have hc₀_pos : 0 < c₀ := hc₀.1
  have hmain : ∀ (u : ℕ) (P : ℕ), 1 ≤ P → alpha0 (2 * P) ≤ u →
      ∀ proc : FoldedPopProcess P,
        (proc.J : ℝ) ≤ c₀ * (starPlus u : ℝ) * (P : ℝ) + B_small * (P : ℝ) := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
      intro P hP ha proc
      by_cases hP200 : P < 200
      · have hs := hsmall P hP hP200 proc
        have : (0 : ℝ) ≤ c₀ * (starPlus u : ℝ) * (P : ℝ) := by positivity
        linarith
      · have hfit := singleton_fit_of_ge_200 P (by omega)
        have hValid := singleton_scaleTree_valid_of_fit P hP hfit
        obtain ⟨hQsz, hQsum, subProcs, hJ⟩ := hc₀.2 P hP proc 1 1 (.internal [.leaf 1]) hValid
        have hlw : leafWeight (.internal [.leaf 1]) 1 = 4 := by decide
        have hS1_eq : scaleS (.internal [.leaf 1]) P 1 = 4 * (alpha0 (2 * P) + 1) ^ 2 := by
          simp [scaleS, hlw]
        by_cases hu4 : u ≤ 4
        · have hsp : starPlus u = 1 := by unfold starPlus; simp [hu4]
          have hsub := subProcs_sum_le _ subProcs B_small (fun Q hQ => by
            obtain ⟨hQ1, hQlt⟩ := hQsz Q hQ
            rw [hS1_eq] at hQlt
            have : alpha0 (2 * P) ≤ 4 := le_trans ha hu4
            have : (alpha0 (2 * P) + 1) ^ 2 ≤ 25 := by nlinarith
            exact hsmall Q.size hQ1 (by omega) (subProcs Q hQ))
          rw [hQsum] at hsub
          rw [hsp]; simp only [Nat.cast_one, mul_one] at hJ ⊢
          linarith
        · have hlt_u : alpha0 u + 1 < u := alpha0_succ_lt u (by omega)
          have hsp : starPlus u = 1 + starPlus (alpha0 u + 1) := by
            rw [starPlus, ite_eq_right hu4, dite_eq_left hlt_u]
          have hA1 := Solution.Ackermann.lem_A_1_ack_basic
          have hsub := subProcs_sum_le _ subProcs
            (c₀ * (starPlus (alpha0 u + 1) : ℝ) + B_small) (fun Q hQ => by
              obtain ⟨hQ1, hQlt⟩ := hQsz Q hQ
              rw [hS1_eq] at hQlt
              have h2Q_le : 2 * Q.size ≤ 2 ^ 20 * u ^ 6 := by
                have hsq : (alpha0 (2 * P) + 1) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
                have hu2 : u ^ 2 ≤ u ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
                have : 16 * (4 * u ^ 2) ≤ 2 ^ 20 * u ^ 6 := by
                  calc 16 * (4 * u ^ 2) = 64 * u ^ 2 := by ring
                    _ ≤ 2 ^ 20 * u ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
                    _ ≤ 2 ^ 20 * u ^ 6 := Nat.mul_le_mul_left _ hu2
                omega
              have ha_Q : alpha0 (2 * Q.size) ≤ alpha0 u + 1 :=
                le_trans (hA1.1.2.2.2.2.1 (2 * Q.size) (2 ^ 20 * u ^ 6) (by omega) h2Q_le)
                  (hA1.2.2.2.2 u (by omega))
              have hres := ih (alpha0 u + 1) hlt_u Q.size hQ1 ha_Q (subProcs Q hQ)
              linarith)
          rw [hQsum] at hsub
          rw [hsp]; push_cast
          simp only [Nat.cast_one, mul_one] at hJ
          linarith
  intro P hP proc
  by_cases hP200 : P < 200
  · have hs := hsmall P hP hP200 proc
    have : (0 : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) := by positivity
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
    have hiter : (fun x : ℕ => alpha0 x + 1)^[t] (alpha0 (2 * P)) ≤ 4 := by
      have h1 := hA1.2.2.2.1 t (alpha0 (2 * P)) (by omega) (Solution.V3Bridge.alpha0_pos (2 * P))
      have h2 : alpha0^[t] (alpha0 (2 * P)) = alpha0 (alpha0^[t] (2 * P)) := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      have h3 : alpha0^[t] (2 * P) ≤ 4 := alpha0_iter_alpha1_le_four (2 * P)
      have h4 : alpha0 (alpha0^[t] (2 * P)) ≤ 2 := by
        by_cases h0 : alpha0^[t] (2 * P) = 0
        · rw [h0, Solution.V3Bridge.alpha0_zero]; omega
        · exact Solution.V3Bridge.alpha0_le_of_le_ack _ 2 (by omega) (by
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
    calc (proc.J : ℝ)
        ≤ c₀ * (starPlus (alpha0 (2 * P)) : ℝ) * (P : ℝ) + B_small * (P : ℝ) := hm
      _ ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + B_small * (P : ℝ) := by gcongr

/-- **Proposition 2.2 (`prop:alpha-star`, verbatim `+ 100 P` bound, no bisection needed)**:
uses the trivial quadratic bound `folded_J_lt_sq_div_two` for `P < 200`. -/
theorem prop_2_2_alpha_star_of_pass_100 {c₀ : ℝ} (hc₀ : IsPassBoundConst c₀) :
    ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
      (proc.J : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 100 * (P : ℝ) :=
  alpha_star_of_pass_base hc₀ fun P hP hlt proc => by
    have hq := folded_J_lt_sq_div_two P hP proc
    have hPP : P * P < 200 * P := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    have hle : proc.J ≤ 100 * P := by omega
    exact_mod_cast hle

/-- **Proposition 2.2 (`prop:alpha-star`)**, parametric in `c₀` and bisection bound `hbis`,
yielding both the sharp `+ 7 P` and verbatim paper `+ 100 P` additive constants. -/
theorem prop_2_2_alpha_star_of_pass {c₀ : ℝ} (hc₀ : IsPassBoundConst c₀)
    (hbis : ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P, proc.J ≤ P * (Nat.clog 2 P - 1)) :
    ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
      (proc.J : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 7 * (P : ℝ) ∧
      (proc.J : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 100 * (P : ℝ) := by
  have h7 := alpha_star_of_pass_base (B_small := 7) hc₀ fun P hP hlt proc => by
    have hclog : Nat.clog 2 P ≤ 8 := by
      have := Nat.clog_mono_right 2 (show P ≤ 2 ^ 8 by omega)
      rwa [Nat.clog_pow 2 8 (by norm_num)] at this
    have hle : proc.J ≤ 7 * P := by
      calc proc.J ≤ P * (Nat.clog 2 P - 1) := hbis P hP proc
        _ ≤ P * 7 := Nat.mul_le_mul_left P (by omega)
        _ = 7 * P := by ring
    exact_mod_cast hle
  intro P hP proc
  have h := h7 P hP proc
  have hPnn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  exact ⟨h, by linarith⟩

/-- **Proposition 2.2 (`prop:alpha-star`)** instantiated with `V3Bridge.mod3_pass_witness`. -/
theorem prop_2_2_alpha_star_fp :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
        (proc.J : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 7 * (P : ℝ) ∧
        (proc.J : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 100 * (P : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hPass⟩ := Solution.V3Bridge.mod3_pass_witness
  exact ⟨c₀, hc₀_pos, prop_2_2_alpha_star_of_pass
    ⟨hc₀_pos, fun P hP proc => (hPass P hP proc).1⟩
    (fun P hP proc => (hPass P hP proc).2)⟩

/-! ## 5. Section 6 End-to-End Assembly (`thm:main`) -/

/-- Log-log arithmetic bound from the Section 6 proof (`main_v4.tex`, line 2162):
if `1 ≤ x ≤ 2^{216^r}` with `r ≥ 1`, then `α*(x) + 1 ≤ 8 r + 2`. -/
theorem alpha1_le_of_le_pow_216 (r x : ℕ) (hr : 1 ≤ r) (hx1 : 1 ≤ x)
    (hxB : x ≤ 2 ^ (216 ^ r)) :
    alphaHierarchy 1 x + 1 ≤ 8 * r + 2 := by
  have h216_lt : 216 ^ r + 1 < 2 ^ (8 * r) := by
    have hgen : ∀ n : ℕ, 1 ≤ n → 216 ^ n + 1 < 2 ^ (8 * n) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have h1 : 216 ^ (k + 1) = 216 * 216 ^ k := by rw [pow_succ']
        have h2 : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
          calc 2 ^ (8 * (k + 1)) = 2 ^ (8 * k + 8) := by ring_nf
            _ = 2 ^ (8 * k) * 2 ^ 8 := by rw [pow_add]
            _ = 256 * 2 ^ (8 * k) := by norm_num; ring
        omega
    exact hgen r hr
  have h16_le : 16 ≤ 2 ^ (216 ^ r) := by
    have h4 : 4 ≤ 216 ^ r := le_trans (by decide : 4 ≤ 216) (Nat.le_self_pow (by omega) 216)
    exact le_trans (by norm_num : 16 = 2 ^ 4).le (Nat.pow_le_pow_right (by norm_num) h4)
  have hx16 : x + 16 ≤ 2 ^ (216 ^ r + 1) := by
    have : 2 ^ (216 ^ r + 1) = 2 ^ (216 ^ r) + 2 ^ (216 ^ r) := by rw [pow_succ]; ring
    omega
  have hlog1 : Nat.log 2 (x + 16) ≤ 216 ^ r + 1 := by
    calc Nat.log 2 (x + 16) ≤ Nat.log 2 (2 ^ (216 ^ r + 1)) := Nat.log_mono_right hx16
      _ = 216 ^ r + 1 := Nat.log_pow (by norm_num) _
  have hlog2 : Nat.log 2 (Nat.log 2 (x + 16)) < 8 * r := by
    by_cases hz : Nat.log 2 (x + 16) = 0
    · rw [hz]; simp; omega
    · exact Nat.log_lt_of_lt_pow hz (lt_of_le_of_lt hlog1 h216_lt)
  have ha1 : alphaHierarchy 1 x ≤ Nat.log 2 (Nat.log 2 (x + 16)) + 2 :=
    (Solution.Ackermann.lem_A_1_ack_basic.2.1.2.2.2.2.2.2.2.1 1 x le_rfl hx1).2.1
  omega

/-- **Equation (6.1) (`eq:J-final`)** via Section 6's one-pass + warm-up proof (`main_v4.tex`,
lines 2150–2175). -/
theorem eq_6_J_final_section6_of_pass {c₀ : ℝ} (hc₀ : IsPassBoundConst c₀)
    (hbis : ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P, proc.J ≤ P * (Nat.clog 2 P - 1)) :
    ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
      (proc.J : ℝ) ≤ (11 * c₀ + 7) * (P : ℝ) * (alphaOmega P : ℝ) := by
  intro P hP proc
  set r := alphaOmega P
  have hr : 1 ≤ r := by
    have := Solution.V3Bridge.alphaOmega_mono_nat 0 P (Nat.zero_le P)
    rwa [Solution.V3Bridge.alphaOmega_zero] at this
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hc₀_pos : 0 < c₀ := hc₀.1
  have hcheap : ∀ (x : ℕ), 1 ≤ x → x ≤ 2 ^ (216 ^ r) → ∀ q : FoldedPopProcess x,
      (q.J : ℝ) ≤ (10 * c₀ + 7) * (r : ℝ) * (x : ℝ) := by
    intro x hx1 hxB q
    have h22 := (prop_2_2_alpha_star_of_pass hc₀ hbis x hx1 q).1
    have ha1 : alphaHierarchy 1 x + 1 ≤ 10 * r := by
      have := alpha1_le_of_le_pow_216 r x hr hx1 hxB
      omega
    have ha1_real : (alphaHierarchy 1 x : ℝ) + 1 ≤ 10 * (r : ℝ) := by exact_mod_cast ha1
    have hxnn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    calc (q.J : ℝ)
        ≤ c₀ * ((alphaHierarchy 1 x : ℝ) + 1) * (x : ℝ) + 7 * (x : ℝ) := h22
      _ ≤ c₀ * (10 * (r : ℝ)) * (x : ℝ) + 7 * (r : ℝ) * (x : ℝ) := by
          have hterm1 : c₀ * ((alphaHierarchy 1 x : ℝ) + 1) * (x : ℝ) ≤
              c₀ * (10 * (r : ℝ)) * (x : ℝ) := by gcongr
          have hterm2 : 7 * (x : ℝ) ≤ 7 * (r : ℝ) * (x : ℝ) := by nlinarith
          linarith
      _ = (10 * c₀ + 7) * (r : ℝ) * (x : ℝ) := by ring
  rcases (thm_6_1_mod4_contraction_v4 P r hP hr).2.1 rfl with
    hlt | ⟨M, T, hValid, _, _, hleaf⟩
  · have hPnn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    have h := hcheap P hP (le_of_lt hlt) proc
    nlinarith
  · obtain ⟨hQsz, hQsum, subProcs, hJ⟩ := hc₀.2 P hP proc r M T hValid
    have hsum := subProcs_sum_le _ subProcs ((10 * c₀ + 7) * (r : ℝ)) (fun Q hQ =>
      hcheap Q.size (hQsz Q hQ).1 (le_of_lt (hleaf Q hQ)) (subProcs Q hQ))
    rw [hQsum] at hsum
    linarith

private theorem folded_J_zero (proc : FoldedPopProcess 0) : proc.J = 0 := by
  rcases proc.hKLBound with ⟨_, hsteps⟩ | ⟨h1, _⟩
  · simp [FoldedPopProcess.J, FoldedPopProcess.rInt, hsteps, collectFoldedPopRots]
  · omega

/-- **Theorem 1.3 (`thm:main`, refined form)** proved by combining Theorem 3.2
(`V3Bridge.thm_3_2_mod1_reduction_11`) with Section 6's `eq_6_J_final_section6_of_pass`. -/
theorem thm_1_3_main_section6_of_pass {c₀ : ℝ} (hc₀ : IsPassBoundConst c₀)
    (hbis : ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P, proc.J ≤ P * (Nat.clog 2 P - 1)) :
    ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes = n →
      ValidDequeSeq init.tree ops →
      dequeSequenceCost init.tree ops ≤
        (max 11 (22 * c₀ + 14)) *
          ((n : ℝ) + (m : ℝ) +
            (popCount ops : ℝ) * (alphaOmega (popCount ops) : ℝ) +
            (ejectCount ops : ℝ) * (alphaOmega (ejectCount ops) : ℝ)) := by
  intro α _ n m init ops hn hValid
  obtain ⟨HL, HR, hred⟩ := Solution.V3Bridge.thm_3_2_mod1_reduction_11 n m init ops hn hValid
  have hJ_any : ∀ (P : ℕ) (p : FoldedPopProcess P),
      (p.J : ℝ) ≤ (11 * c₀ + 7) * (P : ℝ) * (alphaOmega P : ℝ) := by
    intro P p
    rcases P with _ | P'
    · simp [folded_J_zero p]
    · exact eq_6_J_final_section6_of_pass hc₀ hbis (P' + 1) (by omega) p
  have hL := hJ_any (popCount ops) HL
  have hR := hJ_any (ejectCount ops) HR
  set C := max (11 : ℝ) (22 * c₀ + 14)
  have h11 : (11 : ℝ) ≤ C := le_max_left _ _
  have h22 : 22 * c₀ + 14 ≤ C := le_max_right _ _
  have hnm : (0 : ℝ) ≤ (n : ℝ) + (m : ℝ) := by positivity
  have hdL : (0 : ℝ) ≤ (popCount ops : ℝ) * (alphaOmega (popCount ops) : ℝ) := by positivity
  have hdR : (0 : ℝ) ≤ (ejectCount ops : ℝ) * (alphaOmega (ejectCount ops) : ℝ) := by positivity
  nlinarith

/-- Total-cost corollary `O((m + n) · α_ω(m + n))` derived from the refined bound
(`main_v4.tex`, line 2182). -/
theorem thm_1_3_main_total_of_main {C : ℝ} (hC : 0 < C)
    (hmain : ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes = n →
      ValidDequeSeq init.tree ops →
      dequeSequenceCost init.tree ops ≤
        C * ((n : ℝ) + (m : ℝ) +
          (popCount ops : ℝ) * (alphaOmega (popCount ops) : ℝ) +
          (ejectCount ops : ℝ) * (alphaOmega (ejectCount ops) : ℝ))) :
    ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes = n →
      ValidDequeSeq init.tree ops →
      dequeSequenceCost init.tree ops ≤
        (2 * C) * ((m : ℝ) + (n : ℝ)) * (alphaOmega (m + n) : ℝ) := by
  intro α _ n m init ops hn hValid
  have hbd := hmain n m init ops hn hValid
  have hd_sum : popCount ops + ejectCount ops ≤ m := by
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
  have ha1 : 1 ≤ alphaOmega (m + n) := by
    have := Solution.V3Bridge.alphaOmega_mono_nat 0 (m + n) (Nat.zero_le _)
    rwa [Solution.V3Bridge.alphaOmega_zero] at this
  have haL : alphaOmega (popCount ops) ≤ alphaOmega (m + n) :=
    Solution.V3Bridge.alphaOmega_mono_nat _ _ (by omega)
  have haR : alphaOmega (ejectCount ops) ≤ alphaOmega (m + n) :=
    Solution.V3Bridge.alphaOmega_mono_nat _ _ (by omega)
  have hd_real : (popCount ops : ℝ) + (ejectCount ops : ℝ) ≤ (m : ℝ) + (n : ℝ) := by
    exact_mod_cast (show popCount ops + ejectCount ops ≤ m + n by omega)
  have ha1_real : (1 : ℝ) ≤ (alphaOmega (m + n) : ℝ) := by exact_mod_cast ha1
  have haL_real : (alphaOmega (popCount ops) : ℝ) ≤ (alphaOmega (m + n) : ℝ) := by
    exact_mod_cast haL
  have haR_real : (alphaOmega (ejectCount ops) : ℝ) ≤ (alphaOmega (m + n) : ℝ) := by
    exact_mod_cast haR
  have hinner :
      (n : ℝ) + (m : ℝ) +
        (popCount ops : ℝ) * (alphaOmega (popCount ops) : ℝ) +
        (ejectCount ops : ℝ) * (alphaOmega (ejectCount ops) : ℝ) ≤
      2 * ((m : ℝ) + (n : ℝ)) * (alphaOmega (m + n) : ℝ) := by
    have hLnn : (0 : ℝ) ≤ (popCount ops : ℝ) := Nat.cast_nonneg _
    have hRnn : (0 : ℝ) ≤ (ejectCount ops : ℝ) := Nat.cast_nonneg _
    have hmn_nn : (0 : ℝ) ≤ (m : ℝ) + (n : ℝ) := by positivity
    have hann : (0 : ℝ) ≤ (alphaOmega (m + n) : ℝ) := Nat.cast_nonneg _
    nlinarith
  nlinarith

/-- **Theorem 1.3 (`thm:main`)** instantiated with `V3Bridge.mod3_pass_witness`. -/
theorem thm_1_3_main_section6_default :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
        init.tree.num_nodes = n →
        ValidDequeSeq init.tree ops →
        dequeSequenceCost init.tree ops ≤
          C * ((n : ℝ) + (m : ℝ) +
            (popCount ops : ℝ) * (alphaOmega (popCount ops) : ℝ) +
            (ejectCount ops : ℝ) * (alphaOmega (ejectCount ops) : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, hPass⟩ := Solution.V3Bridge.mod3_pass_witness
  refine ⟨max 11 (22 * c₀ + 14), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  exact thm_1_3_main_section6_of_pass
    ⟨hc₀_pos, fun P hP proc => (hPass P hP proc).1⟩
    (fun P hP proc => (hPass P hP proc).2)

end Solution.V4MainAndTree
