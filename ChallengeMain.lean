module

public import Challenge.MainDefinitions

/-!
# Ordinal-`ω` Inverse-Ackermann Deque Bound for Splay Trees — Main Challenge

Minimal, self-contained specification of the paper's main upper bound on splay-tree
deque executions (`main_v4.tex`, Theorem 1.3), importing **only**
`Challenge.MainDefinitions` (with no helper structures or intermediate proof
concepts):

1. `thm_1_3_main`: Theorem 1.3 of `main_v4.tex` — the polymorphic, deletion-sensitive
   bound `Rot(T_0, σ) ≤ C (n + m + d_L α_ω(d_L) + d_R α_ω(d_R))` over any
   `LinearOrder α` and all `n, m ≥ 0` (using the standing convention `α_ω(0) = 1`,
   which holds directly from `alphaOmega`'s definition);
2. `thm_1_3_main_total`: Theorem 1.3 of `main_v4.tex` — the polymorphic total-cost
   bound `Rot(T_0, σ) ≤ C (m + n) α_ω(m + n)` over any `LinearOrder α` using the
   threshold-`4` function `alphaOmega`;
3. `deque_ordinal_omega_ackermann_bound`: the standalone `O((m + n) α_ω(m + n))` bound
   on `BST ℤ` (with threshold-`2` `ordinalOmegaInvAckermann`) from the original
   repository challenge.

All 42 intermediate propositions, lemmas, facts, observations, equations, warm-up
bounds, and reduction theorems across Sections 1–7 and Appendices A–D of `main_v4.tex`
are specified separately in `ChallengeHelpers.lean`.
-/

public section

open SplayTree

/-- **Theorem 1.3** (`thm:main`, Main Theorem — Deletion-Sensitive Bound):
There exists an absolute constant `C > 0` such that for every linear order `α`, every
`n`-node BST `init : BST α` (`n ≥ 0`), and every valid `m`-operation splay-tree deque
sequence `ops` (`m ≥ 0`) with `d_L = popCount ops` and `d_R = ejectCount ops`,
`Rot(T_0, σ) ≤ C (n + m + d_L α_ω(d_L) + d_R α_ω(d_R))`. -/
theorem thm_1_3_main :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
        init.tree.num_nodes = n →
        ValidDequeSeq init.tree ops →
        dequeSequenceCost init.tree ops ≤
          C * ((n : ℝ) + (m : ℝ) +
            (popCount ops : ℝ) * (alphaOmega (popCount ops) : ℝ) +
            (ejectCount ops : ℝ) * (alphaOmega (ejectCount ops) : ℝ)) := by
  sorry

/-- **Theorem 1.3** (`thm:main`, Main Theorem — Total-Cost Bound):
There exists an absolute constant `C > 0` such that for every linear order `α`, every
`n`-node BST `init : BST α` (`n ≥ 0`), and every valid `m`-operation splay-tree deque
sequence `ops` (`m ≥ 0`),
`Rot(T_0, σ) ≤ C (m + n) α_ω(m + n)`. -/
theorem thm_1_3_main_total :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
        init.tree.num_nodes = n →
        ValidDequeSeq init.tree ops →
        dequeSequenceCost init.tree ops ≤
          C * ((m : ℝ) + (n : ℝ)) * (alphaOmega (m + n) : ℝ) := by
  sorry

/-- **Ordinal-`ω` Inverse-Ackermann Deque Bound for Splay Trees** (original benchmark form):
There exists an absolute constant `C > 0` such that for any initial binary search tree `init`
with `n` nodes and any valid sequence `ops` of `m` deque operations (`pop`, `push`, `eject`,
`inject`), the total rotation cost `dequeSequenceCost init.tree ops` is at most
`C * (m + n) * ordinalOmegaInvAckermann (m + n)`. -/
theorem deque_ordinal_omega_ackermann_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ) (init : BST ℤ) (ops : Fin m → DequeOp ℤ),
        init.tree.num_nodes = n →
        ValidDequeSeq init.tree ops →
        dequeSequenceCost init.tree ops ≤
          C * ((m : ℝ) + (n : ℝ)) * (ordinalOmegaInvAckermann (m + n) : ℝ) := by
  sorry

end
