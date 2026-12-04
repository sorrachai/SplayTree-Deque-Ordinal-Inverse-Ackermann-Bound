module

public import Challenge.MainDefinitions
public import Solution.Ackermann
public import Solution.TopAssembly
public import Solution.V4Cascades
public import Solution.V4Pass
public import Solution.V4MainAndTree

/-!
# Ordinal-`ω` Inverse-Ackermann Deque Bound for Splay Trees — Main Solution

Proves all three main challenge theorems specified in `ChallengeMain.lean` (`thm_1_3_main`,
`thm_1_3_main_total`, and `deque_ordinal_omega_ackermann_bound`), aligned to `main_v4.tex`,
without importing `ChallengeMain`, `ChallengeHelpers`, or `ChallengeStandalone`.

`thm_1_3_main` follows the **exact Section 6 closing proof** of `main_v4.tex`:
- Sharp cascade constant `C_casc = 18` (`Solution.V4Cascades.thm_4_1_mod2_cascade_18`),
- Pass constant `C_pass = 18 * 18 + 706 = 1030` (`Solution.V4Pass.thm_5_2_mod3_pass_of_casc`),
- One pass over the exact-height-`r` scale tree (`r = α_ω(P)`, leaf sizes `< 2^{216^r}`),
- Warm-up `prop:alpha-star` inside every remaining leaf block (`J ≤ 11337 · P · α_ω(P)`),
- Reduction with `11 (n + m)` (`C_red = 11`), yielding exact witness
  `C = max 11 (22 * 1030 + 14) = 22674` (and `2 * 22674 = 45348` for `thm_1_3_main_total`).
-/

section Wiring

private theorem w_pass_1030 : Solution.V4MainAndTree.IsPassBoundConst 1030 := by
  have h := Solution.V4Pass.thm_5_2_mod3_pass_of_casc 18
    Solution.V4Cascades.thm_4_1_mod2_cascade_18
  rw [show (18 : ℝ) * 18 + 706 = 1030 by norm_num] at h
  exact ⟨h.1, fun P hP proc => (h.2 P hP proc).1⟩

private theorem w_bisection :
    ∀ (P : ℕ), 1 ≤ P → ∀ proc : SplayTree.FoldedPopProcess P,
      proc.J ≤ P * (Nat.clog 2 P - 1) := by
  have h := Solution.V4Pass.thm_5_2_mod3_pass_of_casc 18
    Solution.V4Cascades.thm_4_1_mod2_cascade_18
  exact fun P hP proc => (h.2 P hP proc).2

private theorem w_thm_1_3_22674 :
    ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α)
      (ops : Fin m → SplayTree.DequeOp α),
      init.tree.num_nodes = n →
      SplayTree.ValidDequeSeq init.tree ops →
      SplayTree.dequeSequenceCost init.tree ops ≤
        (22674 : ℝ) * ((n : ℝ) + (m : ℝ) +
          (SplayTree.popCount ops : ℝ) * (SplayTree.alphaOmega (SplayTree.popCount ops) : ℝ) +
          (SplayTree.ejectCount ops : ℝ) * (SplayTree.alphaOmega (SplayTree.ejectCount ops) : ℝ)) := by
  intro α _ n m init ops hn hval
  have h := Solution.V4MainAndTree.thm_1_3_main_section6_of_pass w_pass_1030 w_bisection
    n m init ops hn hval
  have hconst : max (11 : ℝ) (22 * 1030 + 14) = 22674 := by norm_num
  rwa [hconst] at h

private theorem mul_alphaOmega_max_one (d : ℕ) :
    (d : ℝ) * (SplayTree.alphaOmega (max d 1) : ℝ) =
      (d : ℝ) * (SplayTree.alphaOmega d : ℝ) := by
  rcases d with _ | d <;> simp

private theorem w_thm_1_4_from_v4 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α)
        (ops : Fin m → SplayTree.DequeOp α),
        init.tree.num_nodes = n →
        SplayTree.ValidDequeSeq init.tree ops →
        SplayTree.dequeSequenceCost init.tree ops ≤
          C * ((n : ℝ) + (m : ℝ) +
            (SplayTree.popCount ops : ℝ) *
              (SplayTree.alphaOmega (max (SplayTree.popCount ops) 1) : ℝ) +
            (SplayTree.ejectCount ops : ℝ) *
              (SplayTree.alphaOmega (max (SplayTree.ejectCount ops) 1) : ℝ)) := by
  refine ⟨22674, by norm_num, fun {α} _ n m init ops hn hval => ?_⟩
  rw [mul_alphaOmega_max_one (SplayTree.popCount ops),
      mul_alphaOmega_max_one (SplayTree.ejectCount ops)]
  exact w_thm_1_3_22674 n m init ops hn hval

end Wiring

public section

open SplayTree

/-- **Theorem 1.3** (`thm:main`, Main Theorem — Deletion-Sensitive Bound):
Witnessed with `C = 22674` via the Section 6 proof (`prop:alpha-star` inside leaf blocks of
size `< 2^{216^r}`) using `C_casc = 18` and `C_pass = 1030`. -/
theorem thm_1_3_main :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
        init.tree.num_nodes = n →
        ValidDequeSeq init.tree ops →
        dequeSequenceCost init.tree ops ≤
          C * ((n : ℝ) + (m : ℝ) +
            (popCount ops : ℝ) * (alphaOmega (popCount ops) : ℝ) +
            (ejectCount ops : ℝ) * (alphaOmega (ejectCount ops) : ℝ)) :=
  ⟨22674, by norm_num, w_thm_1_3_22674⟩

/-- **Theorem 1.3** (`thm:main`, Main Theorem — Total-Cost Bound):
Witnessed with `C = 45348 = 2 * 22674` directly from `thm_1_3_main`. -/
theorem thm_1_3_main_total :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
        init.tree.num_nodes = n →
        ValidDequeSeq init.tree ops →
        dequeSequenceCost init.tree ops ≤
          C * ((m : ℝ) + (n : ℝ)) * (alphaOmega (m + n) : ℝ) :=
  ⟨2 * 22674, by norm_num,
    Solution.V4MainAndTree.thm_1_3_main_total_of_main (by norm_num) w_thm_1_3_22674⟩

/-- **Ordinal-`ω` Inverse-Ackermann Deque Bound for Splay Trees** (original benchmark form). -/
theorem deque_ordinal_omega_ackermann_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ) (init : BST ℤ) (ops : Fin m → DequeOp ℤ),
        init.tree.num_nodes = n →
        ValidDequeSeq init.tree ops →
        dequeSequenceCost init.tree ops ≤
          C * ((m : ℝ) + (n : ℝ)) * (ordinalOmegaInvAckermann (m + n) : ℝ) :=
  Solution.TopAssembly.deque_ordinal_omega_ackermann_bound_of_thm_1_4
    w_thm_1_4_from_v4
    Solution.Ackermann.prop_1_3_omega_properties
    Solution.Ackermann.lem_A_1_ack_basic

end
