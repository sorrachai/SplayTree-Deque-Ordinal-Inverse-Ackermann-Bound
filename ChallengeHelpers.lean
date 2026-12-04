module

public import Challenge.V4Definitions

/-!
# Helper Theorems Blueprint (`ChallengeHelpers` — `main_v4.tex`)

This module states all **42** intermediate Propositions, Lemmas, Facts, Observations,
key Equations, Warm-Up bounds, and reduction Theorems of `main_v4.tex` across
Sections 1–7 and Appendices A–D, numbered and ordered identically to `main_v4.tex`.
Every theorem over a one-sided process quantifies over `OneSidedProcess P` (literal
Definition 3.1, with **no** baked-in `hKLBound` field); the upper-spine budget
`κ ≤ 2P - 2 < 2P` (`eq:K-budget`) is proved directly in `eq_3_K_budget`:

* **Section 1 (1)**: `prop_1_2_omega_properties` (Fact 1.2, incl. `x = 0` convention);
* **Section 2 — Warm-Up (4)**: `lem_2_1_one_scale` (Lemma 2.1), `prop_2_2_alpha_star`
  (Proposition 2.2, incl. trivial `2 J < P²` and both `+ 7 P` / `+ 100 P` bounds),
  `warmup_height1_flat_bound` (flat height-1 loop, `O(P α_2(P))`, cited in §2), and
  `warmup_reset_trace_r2` (exact height-2 weight-reset trace);
* **Section 3 — Reduction (8)**: `eq_3_K_budget` (Definition 3.1 invariants & `κ < 2P`),
  `thm_3_2_mod1_reduction` (Theorem 3.2, explicit `C_red = 11`), `fact_3_3_bst_projection`
  (Fact 3.3), and `lem_3_4_cascade_equiv`–`lem_3_8_folded_laws` (Lemmas 3.4–3.8, incl.
  polymorphic reverse-spine init and explicit `PUSH`/`SHIFT` anchor invariance);
* **Section 4 — Cascades (4)**: `thm_4_1_mod2_cascade` (Theorem 4.1),
  `thm_4_1_mod2_cascade_18` (sharp Appendix C bound `6(Δ + 3)N ≤ 18(Δ + 1)N`),
  `prop_4_2_right_reach` (Proposition 4.2, general finite key sets over any `LinearOrder α`
  plus `{1, ..., n}`), and `lem_4_3_preorder_global_eq` (Lemma 4.3, exact equality
  `G(B') = G(B)` at `D = 1`);
* **Section 5 — Multi-Scale Pass (14)**: `thm_5_2_mod3_pass` (Theorem 5.2, witnessed by
  `C_pass = 1030`), `obs_5_3_scale_floor` (Observation 5.3, incl. both upper bounds
  `|𝒫_ℓ| ≤ P/(w_ℓ i_ℓ²)` and `K_X ≤ A_{i_ℓ}(1)` plus `2 ≤ K_X`), `lem_5_4_tree_weights`
  (Lemma 5.4), `fact_5_5_ultrametric` (Fact 5.5), `v4_rotation_partition` (4-way disjoint
  partition `ℛ_leaf ⊔ ℛ_↑ ⊔ ℛ_= ⊔ ℛ_↓` and equivalence with `bLeafExit ∪ bLeafAct`,
  `b1 ∪ bLeafPre`, `b3`, `b2`), `lem_5_6_bucket_leaf` (Lemma 5.6),
  `lem_5_7_bucket_climbing` (Lemma 5.7, incl. Part (1) chain-step & proper ancestor),
  `lem_5_8_bucket_eq_intra` (Lemma 5.8), `lem_5_9_eq_post` (Lemma 5.9),
  `lem_5_10_eq_escape` (Lemma 5.10), `lem_5_11_b3_quotient` (Lemma 5.11, incl. single-rot
  equality and Part (3) exact restriction `G_{p+1} = G_p|_{≥ p+2}`), `lem_5_12_b3_gaps`
  (Lemma 5.12, Part (1) without left-maximality and Part (2) for ALL gaps with `< 15 P`
  witnesses), `lem_5_13_bucket_same_scale` (Lemma 5.13, incl. explicit `O(P)` lead exits),
  and `lem_5_14_bucket_descending` (Lemma 5.14, incl. `|ℛ_↓| ≤ P + r(5P + |ℛ_=|)`);
* **Section 6 — Building the Scale Tree & Final Assembly (4)**: `thm_6_1_mod4_contraction`
  (Theorem 6.1, exact height `T.height = r`), `obs_6_2_build_valid` (Observation 6.2, incl.
  `W = pathWeight addr` on every recursive call `BuildCallTrace`),
  `lem_6_3_build_scale_tree` (Lemma 6.3), and `eq_6_J_final` (Eq. `(6.1)`, `J(H) ≤ 11337 P α_ω(P)`
  via Section 6's `prop:alpha-star` closing step);
* **Section 7 — Concluding Remarks (1)**: `obs_7_1_dyadic_collapse` (Proposition 7.1,
  v4 4-way partition);
* **Appendix A (2)**: `lem_A_1_ack_basic` (Lemma A.1) and `prop_A_2_lob_wainer` (Prop. A.2);
* **Appendix B (1)**: `lem_B_1_fold_steps` (Lemma B.1, both directions + tree bijection +
  exact per-`POP` rotation identity);
* **Appendix C (2)**: `lem_C_1_cascade_potentials` (Lemma C.1) and
  `lem_C_2_summary_general` (Lemma C.2, general `D ≥ 1`);
* **Appendix D (1)**: `lem_D_1_prev_rotation` (Lemma D.1, incl. `(eR e).z ≤ e.z` and
  injectivity of both maps).

The paper's main result (`thm_1_3_main`, `thm_1_3_main_total`) and the original `BST ℤ`
benchmark statement (`deque_ordinal_omega_ackermann_bound`) are specified in the minimal
root challenge file `ChallengeMain.lean`.
-/

public section

open SplayTree


/-! ## 1. Section 1: Growth Rate and Convention Invariance of `α_ω` -/

/-- **Fact 1.2** (`prop:omega-properties`, Growth Rate and Convention Invariance):
With `α_0(0) = α_r(0) = α_ω(0) = 1`: `α_ω` is non-decreasing on all `x ≥ 0`, equals `1`
for all `x ≤ A_4(1) = A_2(16) > 2^65536`, diverges to `∞`, satisfies `α_ω(x) < log_2 α_r(x)`
(`2^{α_ω(x)} < α_r(x)`) eventually and `α_ω(x) = o(α_r(x))` for every fixed `r ≥ 1`, and
satisfies `α̃_{ω,diag}(x) - 1 ≤ α_ω(x) ≤ α̃_{ω,diag}(x) + 2` for every `x ≥ 1`. -/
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
  sorry


/-! ## 2. Section 2: Warm-Up — One Scale, `α*`, and Flat Lists -/

/-- **Lemma 2.1** (`lem:one-scale`, A Pass with One Scale):
There is an absolute constant `c₀ > 0` such that for every one-sided process `proc` of size
`P ≥ 1`, with `i := α(2P) + 1`, `N := 4 i²`, and `N ≤ P / 2` (`2 N ≤ P`), cutting
`{1, ..., P}` from left to right into blocks of size `N` (with the last block taking the
`< N` leftover keys) yields a one-sided process `H_Q` of size `|Q|` for each block `Q` with
`J(H) ≤ c₀ P + ∑_Q J(H_Q)`. -/
theorem lem_2_1_one_scale :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : OneSidedProcess P,
        2 * (4 * (alpha0 (2 * P) + 1) ^ 2) ≤ P →
        let i := alpha0 (2 * P) + 1
        let N := 4 * i ^ 2
        let blocks := splitIntervalBySize ⟨1, P⟩ N
        IsContiguousBlockPartition P blocks ∧
        (∀ Q ∈ blocks, N ≤ Q.size ∧ Q.size < 2 * N) ∧
        (∀ idx : ℕ, idx + 1 < blocks.length → (blocks[idx]?).elim True (fun Q => Q.size = N)) ∧
        (blocks.map IntervalBlock.size).sum = P ∧
        ∃ subProcs : (Q : IntervalBlock) → Q ∈ blocks → OneSidedProcess Q.size,
          (proc.J : ℝ) ≤
            c₀ * (P : ℝ) +
              ((blocks.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum : ℝ) := by
  sorry

/-- **Proposition 2.2** (`prop:alpha-star`, One Scale per Pass — Pettie's `α*` Bound):
Every one-sided process `H` of size `P ≥ 1` satisfies the trivial bound `2 J(H) < P²`
(`J(H) < P² / 2`) and `J(H) ≤ c₀ (α*(P) + 1) P + 100 P` (and even `+ 7 P` via bisection
for `P < 200`), hence `J(H) = O(P α*(P))`. -/
theorem prop_2_2_alpha_star :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : OneSidedProcess P,
        2 * proc.J < P * P ∧
        (proc.J : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 7 * (P : ℝ) ∧
        (proc.J : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 100 * (P : ℝ) := by
  sorry

/-- **Section 2 Remark (`main_v4.tex`, Flat Multi-Scale Loop `α**`):**
Repeating height-`1` flat multi-scale passes yields `J(H) = O(P α_2(P))` for every
one-sided process `H` of size `P ≥ 1`. -/
theorem warmup_height1_flat_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : OneSidedProcess P,
        (proc.J : ℝ) ≤ C * (P : ℝ) * (alphaHierarchy 2 P : ℝ) := by
  sorry

/-- **Section 2 Arithmetic Sanity Check (Exact Weight Reset at Height `r = 2`):**
Starting from `P = A_m(1)` with `m = A_6(1) - 1`, verifies the exact reset from child
`(1, 3)` (`N_cand = 3600 > 2048`) to sibling `(2, 1)` (`N_3 = 1600 ≤ 2048`). -/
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
    ValidScaleTree P 2 3 T := by
  sorry


/-! ## 3. Section 3: One-Sided Processes and Global Reduction -/

/-- **Definition 3.1 Invariants & Equation `(3.1)`** (`def:folded-pop`, `eq:K-budget`):
Derived directly from `OneSidedProcess P` (**with no baked-in `hKLBound` field**):
at every time `τ`, `H_τ` is a BST on a subset of `{1, ..., P}`, `H_τ = ∅ ↔ β(τ) = none`,
the boundary `β(τ)` lies on the left spine of `H_τ`, and the root of `H_τ` has no right
child. Moreover `P = 0 → steps = []`, and for `P ≥ 1` the number `κ` of `SHIFT` and
`UPPERROT` steps satisfies `κ ≤ 2P - 2 < 2P`. -/
theorem eq_3_K_budget (P : ℕ) (proc : OneSidedProcess P) :
    (∀ τ : ℕ, τ ≤ proc.steps.length →
      (proc.treeAt τ).IsBST ∧
      keyFinset (proc.treeAt τ) ⊆ Finset.Icc 1 P ∧
      (proc.treeAt τ = .nil ↔ proc.b1At τ = none) ∧
      (∀ b, proc.b1At τ = some b → b ∈ leftSpine (proc.treeAt τ)) ∧
      rootHasNoRightChild (proc.treeAt τ)) ∧
    (P = 0 → proc.steps = []) ∧
    (1 ≤ P → proc.kappa ≤ 2 * P - 2 ∧ proc.kappa < 2 * P) := by
  sorry

/-- **Theorem 3.2** (`thm:mod1-reduction`, Reduction to One-Sided Processes):
For every `n`-node BST `init : BST α` and every valid `m`-operation deque execution `ops`
with `d_L = popCount ops` and `d_R = ejectCount ops`, there exist one-sided processes
`H_L` of size `d_L` and `H_R` of size `d_R` (`J(∅) = 0` when a deletion count is `0`)
such that `Rot(T_0, σ) ≤ 2 J(H_L) + 2 J(H_R) + 11 (n + m)`. -/
theorem thm_3_2_mod1_reduction :
    ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes = n →
      ValidDequeSeq init.tree ops →
      ∃ (HL : OneSidedProcess (popCount ops)) (HR : OneSidedProcess (ejectCount ops)),
        dequeSequenceCost init.tree ops ≤
          2 * (HL.J : ℝ) + 2 * (HR.J : ℝ) + 11 * ((n : ℝ) + (m : ℝ)) := by
  sorry

/-- **Fact 3.3** (`lem:projection-stub`, BST Projection Under Rotations and Splicing):
`LCA`-closed subsets `S` induce valid BSTs `T|_S` on `V(T) ∩ S`, commute with single
rotations `[x, y]` whenever `S` stays `LCA`-closed in `T'`, and commute with splicing out
`min V(T)` or `max V(T)` while preserving `LCA`-closure. -/
theorem fact_3_3_bst_projection {α : Type} [LinearOrder α]
    (t : BinaryTree α) (S : Set α) (ht : t.IsBST) (hLCA : IsLCAClosed t S) :
    ((restrictTree t S).IsBST ∧ ∀ v : α, v ∈ restrictTree t S ↔ v ∈ t ∧ v ∈ S) ∧
    (∀ x y : α, IsSingleRotEdge t x y →
      let t' := rotateEdge t x y
      IsLCAClosed t' S →
        (x ∈ S ∧ y ∈ S →
          IsSingleRotEdge (restrictTree t S) x y ∧
            restrictTree t' S = rotateEdge (restrictTree t S) x y) ∧
        (¬ (x ∈ S ∧ y ∈ S) → restrictTree t' S = restrictTree t S)) ∧
    (t ≠ .nil →
      (let tMin := spliceMin t
       IsLCAClosed tMin S ∧
         ∀ xMin : α, t.minKey? = some xMin →
           (xMin ∈ S →
             (restrictTree t S).minKey? = some xMin ∧
               restrictTree tMin S = spliceMin (restrictTree t S)) ∧
           (xMin ∉ S → restrictTree tMin S = restrictTree t S)) ∧
      (let tMax := spliceMax t
       IsLCAClosed tMax S ∧
         ∀ xMax : α, t.maxKey? = some xMax →
           (xMax ∈ S →
             (restrictTree t S).maxKey? = some xMax ∧
               restrictTree tMax S = spliceMax (restrictTree t S)) ∧
           (xMax ∉ S → restrictTree tMax S = restrictTree t S))) := by
  sorry

/-- **Lemma 3.4** (`lem:cascade-equiv`, Cascade Equivalence of `POP` and `EJECT`). -/
theorem lem_3_4_cascade_equiv {α : Type} [LinearOrder α]
    (t : BinaryTree α) (ht : t.IsBST) (hne : t ≠ .nil) :
    (let k := (leftSpine t).length - 1
     let r := k / 2
     (leftSpine t).length = k + 1 ∧
       (k = 2 * r ∨ k = 2 * r + 1) ∧
       (popCascadePairs t).length = r ∧
       popCost t = (k : ℝ) ∧
       SplayTree.pop t = popCascade t) ∧
    (let k' := (rightSpineBottomUp t).length - 1
     let r' := k' / 2
     (rightSpineBottomUp t).length = k' + 1 ∧
       (k' = 2 * r' ∨ k' = 2 * r' + 1) ∧
       (ejectCascadePairs t).length = r' ∧
       ejectCost t = (k' : ℝ) ∧
       SplayTree.eject t = ejectCascade t) := by
  sorry

/-- **Lemma 3.5** (`lem:nested-keys`, Offline Three-Way Key Assignment). -/
theorem lem_3_5_nested_keys {α : Type} [LinearOrder α] {m : ℕ}
    (init : BST α) (ops : Fin m → DequeOp α) (hValid : ValidDequeSeq init.tree ops) :
    ∃ asn : ThreeWayKeyAssignment init ops,
      asn.VL.card = popCount ops ∧
      asn.VM.card + 2 * (popCount ops + ejectCount ops) = init.tree.num_nodes + m ∧
      asn.VR.card = ejectCount ops ∧
      asn.everPresentKeys = asn.VL ∪ asn.VM ∪ asn.VR ∧
      (∀ x ∈ asn.VL, ∀ y ∈ asn.VM, x < y) ∧
      (∀ y ∈ asn.VM, ∀ z ∈ asn.VR, y < z) := by
  sorry

/-- **Lemma 3.6** (`lem:spine-accounting`, Joint Spine Potential Accounting). -/
theorem lem_3_6_spine_accounting {α : Type} [LinearOrder α] (n m : ℕ)
    (init : BST α) (ops : Fin m → DequeOp α)
    (hn : init.tree.num_nodes = n) (hValid : ValidDequeSeq init.tree ops)
    (asn : ThreeWayKeyAssignment init ops) :
    dequeSequenceCost init.tree ops ≤
      2 * (asn.cPopU : ℝ) + 2 * (asn.cEjectW : ℝ) + 9 * ((n : ℝ) + (m : ℝ)) ∧
    asn.ejectInducedLeftRotsOnU ≤ 2 * popCount ops - 2 ∧
    asn.popInducedRightRotsOnW ≤ 2 * ejectCount ops - 2 ∧
    (∀ i : Fin m, (asn.opsR i).isEject →
      let pairs := (open Classical in
        (ejectCascadePairs (asn.treeAt i.castSucc)).filter
          (fun p => p.1 ∈ asn.VL ∧ p.2 ∈ asn.VL))
      (∀ p ∈ pairs, p.1 ∈ rightSpine (asn.U i.castSucc) ∧
        p.2 ∈ rightSpine (asn.U i.castSucc) ∧ p.2 < p.1) ∧
      asn.U i.succ = pairs.foldl (fun acc p => rotateLeftEdge acc p.1 p.2) (asn.U i.castSucc)) ∧
    (∀ i : Fin m, (asn.opsR i).isPop →
      let pairs := (open Classical in
        (popCascadePairs (asn.treeAt i.castSucc)).filter
          (fun p => p.1 ∈ asn.VR ∧ p.2 ∈ asn.VR))
      (∀ p ∈ pairs, p.1 ∈ leftSpine (asn.W i.castSucc) ∧
        p.2 ∈ leftSpine (asn.W i.castSucc) ∧ p.1 < p.2) ∧
      asn.W i.succ = pairs.foldl (fun acc p => rotateRightEdge acc p.1 p.2) (asn.W i.castSucc)) := by
  sorry

/-- **Lemma 3.7** (`lem:emptying-sim`, One-Sided Simulation):
(1a) Any BST over **any** linear order `α` can be built from `∅` by inserting a new smallest
key at the root and performing left rotations at the root (`n₀` pushes, `n₀ - |RS(H)|` root
left rotations);
(1b) Same on `{1, ..., P} ⊆ ℕ` as `OneSidedOp`s;
(2) Whenever `d_L ≥ 1`, there is an unfolded execution `HL : OneSidedPopExec d_L` with
`C_POP(HL) = C_POP(U)` and a one-sided process `proc : OneSidedProcess d_L` with
`C_POP(U) ≤ d_L + J(proc)`. -/
theorem lem_3_7_emptying_sim :
    -- Part (1a): Reverse-spine initialization over any linear order `α`
    (∀ {α : Type} [LinearOrder α] (H_init : BinaryTree α),
      H_init.IsBST →
      ∃ initSteps : List (RevSpineOp α),
        ValidRevSpineOps .nil initSteps ∧
        initSteps.foldl RevSpineOp.step .nil = H_init ∧
        (initSteps.filter (fun | .push _ => true | _ => false)).length = H_init.num_nodes ∧
        (initSteps.filter (fun | .rotLeftRoot => true | _ => false)).length =
          H_init.num_nodes - (rightSpine H_init).length) ∧
    -- Part (1b): Reverse-spine initialization on `{1, ..., P} ⊆ ℕ`
    (∀ (P n₀ : ℕ) (H_init : BinaryTree ℕ),
      H_init.IsBST → H_init.num_nodes = n₀ → keyFinset H_init ⊆ Finset.Icc 1 P →
      ∃ initSteps : List OneSidedOp,
        ValidOneSidedOps P .nil initSteps ∧
        initSteps.foldl OneSidedOp.step .nil = H_init ∧
        (initSteps.filter (fun | .push _ => true | _ => false)).length = n₀ ∧
        (initSteps.filter (fun | .pop _ => true | _ => false)).length = 0 ∧
        (initSteps.filter (fun | .rightSpineLeftRot _ => true | _ => false)).length =
          n₀ - (rightSpine H_init).length ∧
        (∀ op ∈ initSteps, ∀ d : ℕ, op = .rightSpineLeftRot d → d = 1)) ∧
    -- Part (2): Emptying one-sided simulation producing both `OneSidedPopExec` and `OneSidedProcess`
    (∀ {α : Type} [LinearOrder α] {m : ℕ} (init : BST α) (ops : Fin m → DequeOp α)
       (asn : ThreeWayKeyAssignment init ops),
      ValidDequeSeq init.tree ops → 1 ≤ popCount ops →
      (∃ HL : OneSidedPopExec (popCount ops),
        HL.cPop = asn.cPopU ∧ HL.kL ≤ 2 * popCount ops - 2 ∧ HL.kL < 2 * popCount ops) ∧
      (∃ proc : OneSidedProcess (popCount ops),
        asn.cPopU ≤ popCount ops + proc.J)) := by
  sorry

/-- **Lemma 3.8** (`lem:folded-laws`, Anchors and Frozen Intervals):
For every `proc : OneSidedProcess P` (`P ≥ 1`, no `hKLBound`):
(1) Anchors only move up: `v < anc_τ(v)`, `PUSH` and `SHIFT` leave every existing vertex's
anchor unchanged, `UPPERROT [u, v]` updates only `anc(u) : v ↦ anc(v)`, `POP(s)` updates
only `anc(x) : y ↦ z` for each pop rotation `(x, y, z)`, so `anc_τ(v)` is non-decreasing
and ancestor sets shrink;
(2) Left-spine interval partition and frozen intervals: after `e = (x, y, z)` at `POP(s)`,
no key `> x` is inserted and no key strictly between `x` and `z` lies on the left spine
until `POP(x)`. -/
theorem lem_3_8_folded_laws (P : ℕ) (hP : 1 ≤ P) (proc : OneSidedProcess P) :
    -- Part (1): Anchors only move up (incl. explicit `PUSH` and `SHIFT` invariance)
    ((∀ τ : ℕ, τ ≤ proc.steps.length →
        (proc.treeAt τ).IsBST ∧
        keyFinset (proc.treeAt τ) ⊆ Finset.Icc 1 P ∧
        postorderL2OnV (proc.treeAt τ) = (proc.treeAt τ).toKeyList ∧
        ∀ v ∈ proc.treeAt τ, v < foldedParent P (proc.treeAt τ) v) ∧
     (∀ τ w : ℕ, τ < proc.steps.length → proc.steps[τ]? = some (.push w) →
        ∀ v ∈ proc.treeAt τ,
          foldedParent P (proc.treeAt (τ + 1)) v = foldedParent P (proc.treeAt τ) v) ∧
     (∀ τ : ℕ, τ < proc.steps.length → proc.steps[τ]? = some .shift →
        ∀ v ∈ proc.treeAt τ,
          foldedParent P (proc.treeAt (τ + 1)) v = foldedParent P (proc.treeAt τ) v) ∧
     (∀ τ u v : ℕ, τ < proc.steps.length → proc.steps[τ]? = some (.upperRot u v) →
        let z := foldedParent P (proc.treeAt τ) v
        foldedParent P (proc.treeAt (τ + 1)) u = z ∧
        ∀ w ∈ proc.treeAt (τ + 1), w ≠ u →
          foldedParent P (proc.treeAt (τ + 1)) w = foldedParent P (proc.treeAt τ) w) ∧
     (∀ s : ℕ, 1 ≤ s → s ≤ P →
        let τ := proc.popStepIdx s
        (∀ e ∈ proc.rInt, e.stepIdx = τ →
          foldedParent P (proc.treeAt (τ + 1)) e.x = e.z) ∧
        (∀ w ∈ proc.treeAt (τ + 1), (∀ e ∈ proc.rInt, e.stepIdx = τ → w ≠ e.x) →
          foldedParent P (proc.treeAt (τ + 1)) w = foldedParent P (proc.treeAt τ) w)) ∧
     (∀ τ₁ τ₂ v : ℕ, τ₁ ≤ τ₂ → τ₂ ≤ proc.steps.length →
        v ∈ proc.treeAt τ₁ → v ∈ proc.treeAt τ₂ →
        foldedParent P (proc.treeAt τ₁) v ≤ foldedParent P (proc.treeAt τ₂) v ∧
        l2Ancestors P (proc.treeAt τ₂) v ⊆ l2Ancestors P (proc.treeAt τ₁) v)) ∧
    -- Part (2): Spine interval partition and `(x, z)` frozen intervals
    ((∀ τ : ℕ, τ ≤ proc.steps.length → proc.treeAt τ ≠ .nil →
        let ls := leftSpine (proc.treeAt τ)
        ∀ idx : Fin ls.length,
          let u_i := ls[idx]
          let u_next := if h : idx.val + 1 < ls.length then ls[idx.val + 1] else P + 1
          insert u_i (keyFinset ((subtreeAtKey (proc.treeAt τ) u_i).right)) =
            keyFinset (proc.treeAt τ) ∩ Finset.Icc u_i (u_next - 1)) ∧
     (∀ e ∈ proc.rInt,
        1 ≤ e.s ∧ e.s < e.x ∧ e.x < e.y ∧ e.y < e.z ∧ e.z ≤ P ∧
        (∀ τ' ∈ Finset.Ico (e.stepIdx + 1) (proc.popStepIdx e.x),
          ∀ w : ℕ, proc.steps[τ']? = some (.push w) → w < e.x) ∧
        (∀ τ ∈ Finset.Icc (e.stepIdx + 1) (proc.popStepIdx e.x),
          ∀ w ∈ leftSpine (proc.treeAt τ), ¬ (e.x < w ∧ w < e.z)))) := by
  sorry


/-! ## 4. Section 4: Bounded-Gap Right Cascades -/

/-- **Theorem 4.1** (`thm:mod2-cascade`, Cascades with Gaps — Existential Form):
There exists an absolute constant `C_casc > 0` such that `C^Δ_{2i}(N) ≤ C_casc (Δ + 1) N`
for all `i ≥ 1`, `Δ ≥ 0`, and `1 ≤ N ≤ A_i(1)`. (Witnessed by `C_casc = 18`.) -/
theorem thm_4_1_mod2_cascade :
    ∃ C_casc : ℝ, IsCascadeBoundConst C_casc := by
  sorry

/-- **Theorem 4.1 / Appendix C** (`thm:mod2-cascade`, Sharp Constant `18`):
For all `i ≥ 1`, `Δ ≥ 0`, and `1 ≤ N ≤ A_i(1)`, every pure-right-rotation trajectory on
an `N`-node BST executes at most `6 (Δ + 3) N ≤ 18 (Δ + 1) N` `Δ`-gapped right
`(2i)`-cascades; in particular `IsCascadeBoundConst 18`. -/
theorem thm_4_1_mod2_cascade_18 :
    IsCascadeBoundConst 18 ∧
    ∀ (i Δ' N : ℕ) {α : Type} [LinearOrder α]
      (B₀ : BinaryTree α) (traj : List (RightCascadeTrajStep α)),
      1 ≤ i → 1 ≤ N → N ≤ ackermann i 1 →
      B₀.IsBST → B₀.num_nodes = N →
      ValidRightCascadeTraj Δ' (2 * i) B₀ traj →
      countCascadeBatches traj ≤ 6 * (Δ' + 3) * N := by
  sorry

/-- **Proposition 4.2** (`prop:right-reach`, Reachability by Right Rotations):
For **any** linear order `α` and **any** two BSTs `t₁, t₂ : BinaryTree α` on the same
(possibly empty) finite key set, `t₂` is reachable from `t₁` by right rotations iff
`R_{t₁}(v) ≤ R_{t₂}(v)` for every key `v`; in particular on `{1, ..., n}` (`n ≥ 1`). -/
theorem prop_4_2_right_reach :
    (∀ {α : Type} [LinearOrder α] (t₁ t₂ : BinaryTree α),
      t₁.IsBST → t₂.IsBST → (∀ v : α, v ∈ t₁ ↔ v ∈ t₂) →
      (RightRotReachable t₁ t₂ ↔ RightReachLe t₁ t₂)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (t₁ t₂ : BinaryTree ℕ),
      t₁.IsBST → t₂.IsBST →
      keyFinset t₁ = Finset.Icc 1 n → keyFinset t₂ = Finset.Icc 1 n →
      (RightRotReachable t₁ t₂ ↔ ∀ v ∈ Finset.Icc 1 n, rightReach t₁ v ≤ rightReach t₂ v)) := by
  sorry

/-- **Lemma 4.3** (`lem:preorder-global`, Tree of Block Roots — Exact Equality at `D = 1`):
(1) The set of block roots (`D = 1`) is `LCA`-closed in `B`, and `blockRootSummaryBST B blocks`
(= `normalizeBST (preorderSummaryBST B blocks 1)`) is a BST on `{1, ..., K}`;
(2) Under any right rotation `[u, v]` on `B`, if `u` and `v` are roots of two different
blocks `q_u < q_v`, then `G(B') = rotateRightEdge G(B) q_u q_v`; in **all other cases**
(including when `u` and `v` lie in the same block), `G(B') = G(B)` literally. -/
theorem lem_4_3_preorder_global_eq (N : ℕ) (hN : 1 ≤ N)
    (B : BinaryTree ℕ) (hB : B.IsBST) (hkB : keyFinset B = Finset.Icc 1 N)
    (blocks : List IntervalBlock) (hPart : IsContiguousBlockPartition N blocks) :
    -- Part (1)
    (IsLCAClosed B (preorderSummarySet B blocks 1 : Set ℕ) ∧
     (preorderSummaryBST B blocks 1).IsBST ∧
     keyFinset (preorderSummaryBST B blocks 1) = preorderSummarySet B blocks 1 ∧
     (preorderSummarySet B blocks 1).card = blocks.length ∧
     (blockRootSummaryBST B blocks).IsBST ∧
     keyFinset (blockRootSummaryBST B blocks) = Finset.Icc 1 blocks.length ∧
     normalizeBST (preorderSummaryBST B blocks 1) = blockRootSummaryBST B blocks) ∧
    -- Part (2): exact inter-block rotation and exact equality `G(B') = G(B)` otherwise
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
  sorry


/-! ## 5. Section 5: A Pass Over a Scale Tree -/

/-- **Theorem 5.2** (`thm:mod3-pass`, Pass Theorem & Bisection Bound):
With absolute constant `C_pass > 0` (witnessed by `C_pass = 18 * 18 + 706 = 1030`), for
every one-sided process `proc : OneSidedProcess P` (`P ≥ 1`, no `hKLBound`):
(1) for every `ValidScaleTree P r M T`, leaf subprocesses `H_Q : OneSidedProcess |Q|` satisfy
`J(H) ≤ C_pass r P + ∑_Q J(H_Q)`;
(2) elementary bisection gives `J(H) ≤ P (⌈log_2 P⌉ - 1)`. -/
theorem thm_5_2_mod3_pass :
    ∃ C_pass : ℝ, 0 < C_pass ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : OneSidedProcess P,
        (∀ (r M : ℕ) (T : ScaleTree), ValidScaleTree P r M T →
          let leaves := scaleTreePartitionChain T P M (Fin.last M)
          (∀ Q ∈ leaves, 1 ≤ Q.size ∧ Q.size < 2 * scaleS T P M) ∧
          (leaves.map IntervalBlock.size).sum = P ∧
          ∃ subProcs : (Q : IntervalBlock) → Q ∈ leaves → OneSidedProcess Q.size,
            (proc.J : ℝ) ≤
              C_pass * (r : ℝ) * (P : ℝ) +
                ((leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum : ℝ)) ∧
        proc.J ≤ P * (Nat.clog 2 P - 1) := by
  sorry

/-- **Observation 5.3** (`obs:scale-floor`, Block Sizes & Scale Floors):
At every scale `ℓ ∈ {1, ..., M}` of a `ValidScaleTree P r M T`:
`i_ℓ ≥ 5`, `w_ℓ ≥ 4`, `N_ℓ ≥ 25 w_ℓ ≥ 100`, `N_{ℓ-1} ≥ 2 N_ℓ ≥ 200`,
`|𝒫_ℓ| ≤ P / (w_ℓ i_ℓ²)`, and every block `X ∈ 𝒫_{ℓ-1}` has `2 ≤ K_X ≤ A_{i_ℓ}(1)`
sub-blocks. -/
theorem obs_5_3_scale_floor (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ M →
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
  sorry

/-- **Lemma 5.4** (`lem:tree-weights`, Height-Independent Weight Convergence):
`∑_{ℓ=1}^M 1 / w_ℓ < 1 / 2`, per-depth internal-node sums `≤ 2^{-δ}` (strict for `δ ≥ 1`),
`∑_{ν ∈ 𝒯_int} 1 / w(ν) < 2`, and total slots `Σ_𝒯 < P / 50` (hence `< P / 2`). -/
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
  sorry

/-- **Fact 5.5** (`fact:ultrametric`, Ultrametric Rule):
For `1 ≤ a < b < c ≤ P`, `sep(a, c) = min(sep(a, b), sep(b, c))`. -/
theorem fact_5_5_ultrametric {M : ℕ} (P : ℕ)
    (chain : Fin (M + 1) → List IntervalBlock)
    (hChain : IsNestedPartitionChain P chain)
    (a b c : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ P) :
    partSepScale P chain a c =
      min (partSepScale P chain a b) (partSepScale P chain b c) := by
  sorry

/-- **Section 5.2 Four-Way Rotation Partition** (`subsec:bucket-defs`):
For every `proc : OneSidedProcess P` (`P ≥ 1`, `M ≥ 1`), the four classes `ℛ_leaf`
(`λ = ρ = M + 1`), `ℛ_↑` (`λ < ρ`), `ℛ_=` (`λ = ρ ≤ M`), and `ℛ_↓` (`λ > ρ`) are pairwise
disjoint, partition `proc.rInt` (`J(H) = |ℛ_leaf| + |ℛ_↑| + |ℛ_=| + |ℛ_↓|`), and coincide
with `bLeafExit ∪ bLeafAct`, `b1 ∪ bLeafPre`, `b3`, and `b2` on the associated
`FoldedPopProcess`. -/
theorem v4_rotation_partition {M : ℕ} (P : ℕ) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock)
    (hChain : IsNestedPartitionChain P chain) :
    let rLeaf := proc.leafRotations chain
    let rUp := proc.climbingRotations chain
    let rEq := proc.sameScaleRotations chain
    let rDown := proc.descendingRotations chain
    Disjoint rLeaf rUp ∧ Disjoint rLeaf rEq ∧ Disjoint rLeaf rDown ∧
    Disjoint rUp rEq ∧ Disjoint rUp rDown ∧ Disjoint rEq rDown ∧
    proc.rInt = rLeaf ∪ rUp ∪ rEq ∪ rDown ∧
    proc.J = rLeaf.card + rUp.card + rEq.card + rDown.card ∧
    ∃ fp : FoldedPopProcess P,
      fp.steps = proc.steps ∧
      rLeaf = leafRotations P fp chain ∧
      rUp = climbingRotations P fp chain ∧
      rEq = sameScaleRotations P fp chain ∧
      rDown = descendingRotations P fp chain := by
  sorry

/-- **Lemma 5.6** (`lem:bucket-leaf`, Leaf Rotations `ℛ_leaf`):
With `main_v4.tex`'s grouping (`ℛ_leaf`: `s, x, y` in one block of `𝒫_M`, i.e.,
`bLeafExit ∪ bLeafAct`), there is a one-sided process `H_Q` of size `|Q|` for every block
`Q ∈ 𝒫_M` such that `|ℛ_leaf| ≤ P + ∑_{Q ∈ 𝒫_M} J(H_Q)`. -/
theorem lem_5_6_bucket_leaf {M : ℕ} (P : ℕ) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock)
    (hChain : IsNestedPartitionChain P chain) :
    let leaves := chain (Fin.last M)
    (leaves.map IntervalBlock.size).sum = P ∧
    (∀ Q ∈ leaves, 1 ≤ Q.size) ∧
    ∃ subProcs : (Q : IntervalBlock) → Q ∈ leaves → OneSidedProcess Q.size,
      (proc.leafRotations chain).card ≤
        P + (leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum := by
  sorry

/-- **Lemma 5.7** (`lem:bucket-b1`, Climbing Rotations `ℛ_↑` = `b1 ∪ bLeafPre`):
(1) For every non-terminal climbing rotation `e`, its successor `e⁺` is climbing, and
either `ρ(e⁺) = M + 1` or `ν(e⁺)` is a **proper ancestor** of `ν(e)`;
(2) There are at most `3 P` terminal climbing rotations (in fact `< (51 / 25) P`);
(3) `|ℛ_↑| ≤ (r + 1) |terminal| ≤ 3 (r + 1) P`, and `|entries| ≤ |terminal| ≤ 3 P`. -/
theorem lem_5_7_bucket_climbing (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
    let rUp := proc.climbingRotations chain
    let term := proc.climbingTerminal T chain
    let entries := proc.climbingEntries T chain
    term ⊆ rUp ∧
    -- Part (1): chain-step property
    (∀ e ∈ rUp \ term,
      ∃ eNext ∈ rUp,
        proc.nextCascadeRot? e = some eNext ∧
        eNext.stepIdx = e.stepIdx ∧
        eNext.s = e.s ∧
        eNext.j = e.j + 1 ∧
        eNext.x = e.z ∧
        (rotRightScale P chain eNext = M + 1 ∨
          (rotRightScale P chain eNext ≤ M ∧
            ScaleTree.IsProperAncestor
              (lcaScaleTree T (rotLeftScale P chain eNext) (rotRightScale P chain eNext))
              (lcaScaleTree T (rotLeftScale P chain e) (rotRightScale P chain e))))) ∧
    -- Part (2): terminal climbing rotations
    (term.card ≤ 2 * P + 2 * sigmaScaleTree T chain ∧
     (term.card : ℝ) < (51 : ℝ) / 25 * (P : ℝ) ∧
     term.card ≤ 3 * P) ∧
    -- Part (3): total climbing rotations and entries
    (rUp.card ≤ (r + 1) * term.card ∧
     (rUp.card : ℝ) < (51 : ℝ) / 25 * ((r : ℝ) + 1) * (P : ℝ) ∧
     rUp.card ≤ 3 * (r + 1) * P ∧
     entries.card ≤ term.card ∧
     (entries.card : ℝ) < (51 : ℝ) / 25 * (P : ℝ) ∧
     entries.card ≤ 3 * P) := by
  sorry

/-- **Lemma 5.8** (`lem:bucket-b3-intra`, Confined Same-Scale Rotations):
`|confined| ≤ 2 P + kRot + |entries| < (151 / 25) P < 7 P`, independently of `r, M, 𝒯`. -/
theorem lem_5_8_bucket_eq_intra (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
    (proc.sameScaleConfined chain).card ≤
      2 * P + proc.kRot + (proc.climbingEntries T chain).card ∧
    ((proc.sameScaleConfined chain).card : ℝ) < (151 : ℝ) / 25 * (P : ℝ) ∧
    (proc.sameScaleConfined chain).card < 7 * P := by
  sorry

/-- **Lemma 5.9** (`lem:b3-post`, Late Exits):
Across all scales `1 ≤ ℓ ≤ M`, `|lateExit| ≤ κ < 2 P`. -/
theorem lem_5_9_eq_post (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
    (proc.sameScaleLateExit chain).card ≤ proc.kappa ∧ proc.kappa < 2 * P := by
  sorry

/-- **Lemma 5.10** (`lem:b3-escape`, Core Exits That Are Not Lead Exits):
`|coreExit| ≤ 2 ∑_{ℓ, X, p} |leadExit| + |A_esc|` with `|A_esc| < 18 P < 20 P`. -/
theorem lem_5_10_eq_escape (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
    let leadSum := ∑ ℓ : Fin M,
      ((chain ℓ.castSucc).map (fun X =>
        let subs := childSubblocks (chain ℓ.succ) X
        ∑ p ∈ Finset.Icc 1 (subs.length - 1),
          (proc.leadExits chain (ℓ.val + 1) X p).card)).sum
    ∃ A_esc : Finset InternalPopRot,
      A_esc ⊆ proc.sameScaleCoreExit chain ∧
      A_esc.card < 18 * P ∧
      A_esc.card < 20 * P ∧
      (proc.sameScaleCoreExit chain).card ≤ 2 * leadSum + A_esc.card := by
  sorry

/-- **Lemma 5.11** (`lem:b3-quotient`, Tree of Blocks `G_p(τ)`):
For every scale `ℓ`, parent block `X ∈ 𝒫_{ℓ-1}` (`K_X ≥ 2`), and `1 ≤ p ≤ K_X - 1`:
(1) `G_p(τ)` is a BST on `{p + 1, ..., K_X}` evolving purely by right rotations;
(2) every core exit `e = (x, y, z)` of phase `p` (`x ∈ X_b, y ∈ X_q`) is an exact right
rotation `[b, q]` along `LS(G_p(s⁻))` (both single-rotation equality on `B_p` and
reachability across the full `POP(s)`);
(3) for `p ≤ K_X - 2`, at the beginning of phase `p + 1`, `G_{p+1}` is literally the
restriction of `G_p` to `{p + 2, ..., K_X}` (without its smallest node `X_{p+1}`), plus
phase concatenation via `topEmbedPhase`. -/
theorem lem_5_11_b3_quotient (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : OneSidedProcess P)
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
      tStart ≤ proc.tauEmpty (subblock1 subs p) ∧
      proc.tauEmpty (subblock1 subs p) ≤ tEnd ∧
      -- Part (1): BST on `{p + 1, ..., K_X}` evolving by right rotations
      (∀ τ ∈ Finset.Icc tStart tEnd,
        let G := proc.phaseSummaryBST chain ℓ_val X p τ
        G.IsBST ∧ keyFinset G = Finset.Icc (p + 1) K_X) ∧
      (∀ τ₁ τ₂ : ℕ, tStart ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ tEnd →
        RightRotReachable
          (proc.phaseSummaryBST chain ℓ_val X p τ₁)
          (proc.phaseSummaryBST chain ℓ_val X p τ₂)) ∧
      -- Part (2): single-rotation equality AND full-step reachability for core exits
      (∀ e ∈ proc.phaseCoreExits chain ℓ_val X p,
        let b := subblockIndex1 subs e.x
        let q := subblockIndex1 subs e.y
        let Bp := proc.phaseBlockBST chain ℓ_val X p e.stepIdx
        let Gs := proc.phaseSummaryBST chain ℓ_val X p e.stepIdx
        let GsNext := proc.phaseSummaryBST chain ℓ_val X p (e.stepIdx + 1)
        p + 1 ≤ b ∧ b < q ∧ q ≤ K_X ∧
        b ∈ leftSpine Gs ∧ q ∈ leftSpine Gs ∧
        IsRightRotEdge Gs b q ∧
        (preorderSummaryBST (rotateRightEdge Bp e.x e.y) (subs.drop p) 1).map
          (subblockIndex1 subs) = rotateRightEdge Gs b q ∧
        RightRotReachable (rotateRightEdge Gs b q) GsNext)) ∧
    -- Remark after Lemma 5.11: phase concatenation via `topEmbedPhase`
    ((∀ p ∈ Finset.Icc 1 (K_X - 2),
        let tBridge := proc.popStepIdx (subblock1 subs (p + 1)).lo
        RightRotReachable
          (topEmbedPhase p (proc.phaseSummaryBST chain ℓ_val X p tBridge))
          (topEmbedPhase (p + 1) (proc.phaseSummaryBST chain ℓ_val X (p + 1) tBridge))) ∧
     (∀ p ∈ Finset.Icc 1 (K_X - 1), ∀ (Δ' k : ℕ) (G : BinaryTree ℕ)
        (traj : List (RightCascadeTrajStep ℕ)),
        G.IsBST → keyFinset G = Finset.Icc (p + 1) K_X →
        ValidRightCascadeTraj Δ' k G traj →
        (topEmbedPhase p G).IsBST ∧
        keyFinset (topEmbedPhase p G) = Finset.Icc 2 K_X ∧
        ValidRightCascadeTraj Δ' k (topEmbedPhase p G) traj ∧
        traj.foldl RightCascadeTrajStep.step (topEmbedPhase p G) =
          topEmbedPhase p (traj.foldl RightCascadeTrajStep.step G))) ∧
    -- Part (3): exact restriction removing smallest node `X_{p+1}`
    (∀ p ∈ Finset.Icc 1 (K_X - 2),
      let tBridge := proc.popStepIdx (subblock1 subs (p + 1)).lo
      proc.phaseSummaryBST chain ℓ_val X (p + 1) tBridge =
        restrictTree (proc.phaseSummaryBST chain ℓ_val X p tBridge) {c : ℕ | p + 2 ≤ c}) := by
  sorry

/-- **Lemma 5.12** (`lem:b3-gaps`, Lead Blocks on the Left Spine — All Gaps, `< 15 P`):
(1) For **every** lead block `Y_t` on `Π = LS(G⁻)` (with **no** left-maximality hypothesis),
`R_{G^+}(Y_t) ≥ R_{G^-}(Y_{t+1})` (plus maximal contiguous run ordering `s(Y_{t+1}) < s(Y_t)`);
(2) Witness sets `U_witness ℓ X p ⊆ Π \ ℱ_p` contain at least `g - 3` witnesses in **every**
gap of `g := b - a - 1` nodes between consecutive lead blocks `Y_a, Y_b` (**no `g > i_ℓ`
restriction!**), with total witnesses
`≤ |confined| + |climbingTerminal| + 2 κ + P < 15 P`. -/
theorem lem_5_12_b3_gaps (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
    -- Part (1)
    (∀ (ℓ : Fin M) (X : IntervalBlock), X ∈ chain ℓ.castSucc →
      let ℓ_val := ℓ.val + 1
      let subs := childSubblocks (chain ℓ.succ) X
      ∀ p ∈ Finset.Icc 1 (subs.length - 1),
        let G₀ := proc.phaseSummaryBST chain ℓ_val X p (proc.popStepIdx (subblock1 subs p).lo)
        let G_end := proc.phaseSummaryBST chain ℓ_val X p (proc.tauEmpty (subblock1 subs p))
        let pi0 := leftSpine G₀
        let Fp := proc.leadBlocks chain ℓ_val X p
        1 ≤ pi0.length ∧
        (∀ c ∈ Fp, c ∈ pi0.dropLast) ∧
        (∀ t : ℕ, t + 1 < pi0.length → (pi0[t]?).getD 0 ∈ Fp →
          rightReach G₀ ((pi0[t + 1]?).getD 0) ≤ rightReach G_end ((pi0[t]?).getD 0)) ∧
        (∀ a b : ℕ, a ≤ b → b + 1 < pi0.length →
          (∀ t : ℕ, a ≤ t → t ≤ b → (pi0[t]?).getD 0 ∈ Fp) →
          (a = 0 ∨ (pi0[a - 1]?).getD 0 ∉ Fp) →
          (pi0[b + 1]?).getD 0 ∉ Fp →
          (∀ t : ℕ, a ≤ t → t < b →
            proc.leadPopKey chain ℓ_val X p ((pi0[t + 1]?).getD 0) <
              proc.leadPopKey chain ℓ_val X p ((pi0[t]?).getD 0)) ∧
          (∀ t : ℕ, a ≤ t → t ≤ b →
            rightReach G₀ ((pi0[b + 1]?).getD 0) ≤ rightReach G_end ((pi0[t]?).getD 0)))) ∧
    -- Part (2): ALL gaps (no `scaleI < g` restriction), total `< 15 P`
    (∃ U_witness : Fin M → IntervalBlock → ℕ → Finset ℕ,
      (∀ (ℓ : Fin M) (X : IntervalBlock), X ∈ chain ℓ.castSucc →
        let ℓ_val := ℓ.val + 1
        let subs := childSubblocks (chain ℓ.succ) X
        ∀ p ∈ Finset.Icc 1 (subs.length - 1),
          let G₀ := proc.phaseSummaryBST chain ℓ_val X p (proc.popStepIdx (subblock1 subs p).lo)
          let pi0 := leftSpine G₀
          let Fp := proc.leadBlocks chain ℓ_val X p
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
       totalU ≤ (proc.sameScaleConfined chain).card + (proc.climbingTerminal T chain).card +
                  2 * proc.kappa + P ∧
       totalU < 15 * P)) := by
  sorry

/-- **Lemma 5.13** (`lem:bucket-b3-exit`, Same-Scale Rotations `ℛ_=` and Lead Exits):
For any `C_casc` with `IsCascadeBoundConst C_casc`, bounds lead exits
`< (9 C_casc + 341) P`, exiting rotations `< (9 C_casc + 341) P`, and total same-scale
rotations `< (9 C_casc + 348) P` — yielding unconditional `< 503 P` lead exits and
`< 510 P` (`< 544 P`) same-scale rotations with `C_casc = 18`. -/
theorem lem_5_13_bucket_same_scale (C_casc : ℝ) (hCcasc : IsCascadeBoundConst C_casc)
    (P r M : ℕ) (T : ScaleTree) (hValid : ValidScaleTree P r M T)
    (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
    let leadSum := ∑ ℓ : Fin M,
      ((chain ℓ.castSucc).map (fun X =>
        let subs := childSubblocks (chain ℓ.succ) X
        ∑ p ∈ Finset.Icc 1 (subs.length - 1),
          (proc.leadExits chain (ℓ.val + 1) X p).card)).sum
    (proc.sameScaleRotations chain).card =
      (proc.sameScaleConfined chain).card + (proc.sameScaleExiting chain).card ∧
    (proc.sameScaleExiting chain).card =
      (proc.sameScaleCoreExit chain).card + (proc.sameScaleLateExit chain).card ∧
    leadSum ≤ (proc.sameScaleCoreExit chain).card ∧
    (leadSum : ℝ) < (9 * C_casc + 341) * (P : ℝ) ∧
    ((proc.sameScaleExiting chain).card : ℝ) < (9 * C_casc + 341) * (P : ℝ) ∧
    ((proc.sameScaleRotations chain).card : ℝ) < (9 * C_casc + 348) * (P : ℝ) ∧
    (C_casc ≤ 18 →
      (leadSum : ℝ) < 503 * (P : ℝ) ∧
      ((proc.sameScaleRotations chain).card : ℝ) < 510 * (P : ℝ) ∧
      ((proc.sameScaleRotations chain).card : ℝ) < 544 * (P : ℝ)) := by
  sorry

/-- **Lemma 5.14** (`lem:bucket-b2`, Descending Rotations `ℛ_↓`):
`|ℛ_↓| ≤ P + r (5 P + |ℛ_=|)` (verbatim from `main_v4.tex`), plus the refined terminal-sink
and `C_casc`-parametric bounds (`< 515 r P` when `C_casc ≤ 18`). -/
theorem lem_5_14_bucket_descending (C_casc : ℝ) (hCcasc : IsCascadeBoundConst C_casc)
    (P r M : ℕ) (T : ScaleTree) (hValid : ValidScaleTree P r M T)
    (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
    let s2 := proc.descendingTerminal T chain
    s2 ⊆ proc.descendingRotations chain ∧
    s2.card ≤ P + 2 * sigmaScaleTree T chain ∧
    (s2.card : ℝ) < (26 : ℝ) / 25 * (P : ℝ) ∧
    s2.card < 2 * P ∧
    (proc.descendingRotations chain).card ≤
      P + r * (s2.card + (proc.climbingEntries T chain).card +
        (proc.sameScaleRotations chain).card) ∧
    (proc.descendingRotations chain).card ≤
      P + r * (5 * P + (proc.sameScaleRotations chain).card) ∧
    ((proc.descendingRotations chain).card : ℝ) < (9 * C_casc + 353) * (r : ℝ) * (P : ℝ) ∧
    ((proc.descendingRotations chain).card : ℝ) < (9 * C_casc + 388) * (r : ℝ) * (P : ℝ) ∧
    (C_casc ≤ 18 →
      ((proc.descendingRotations chain).card : ℝ) < 515 * (r : ℝ) * (P : ℝ) ∧
      ((proc.descendingRotations chain).card : ℝ) < 550 * (r : ℝ) * (P : ℝ)) := by
  sorry


/-! ## 6. Section 6: Building the Scale Tree and Proof of the Main Theorem -/

/-- **Theorem 6.1** (`thm:mod4-contraction`, A Tree of **Exact** Height `r`):
For all `P ≥ 1` and `r ≥ 1`, either `2 P < B := max(α_r(P), 2^{36^r})^{6^r}`, or there
exists a valid scale tree `T` for `P` of **exact** height `T.height = r` with
`2 N_M ≤ B` (so every leaf block has size `< B`); plus the `r = α_ω(P)` and `r = 1`
specializations. -/
theorem thm_6_1_mod4_contraction :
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
  sorry

/-- **Observation 6.2** (`obs:build-valid`, The Construction Is Valid):
Every recursive call `(addr, q, W, S_in)` in `BuildCallTrace r P` satisfies
`W = pathWeight addr` (and `q + addr.length = r`); if `Build(r, 1, P)` does not fail, its
result `T` is a valid scale tree of exact height `r` (every leaf at depth `r`),
`1 ≤ M ≤ ⌊log_2 P⌋`, `N_M = S_out`, `16 ≤ N_ℓ ≤ N_{ℓ-1} / 2`, and every internal node
`ν ∈ internalAddrs T` is reached by a traced call with `W = pathWeight ν`. -/
theorem obs_6_2_build_valid (r P : ℕ) (hr : 1 ≤ r) (hP : 1 ≤ P) :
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
  sorry

/-- **Lemma 6.3** (`lem:build-scale-tree`, What a Call Achieves):
(1) Empty-return lower bound `2 N < 4^{q+1} W (α(2N) + 1)²`;
(2) Degree-`6` contraction `2 N_out ≤ max(W, α_q(N), 2^{36^q})^{6^q}` and root validity. -/
theorem lem_6_3_build_scale_tree (r P : ℕ) (hr : 1 ≤ r) (hP : 1 ≤ P) :
    (∀ δ' W' S' : ℕ, δ' < r → 1 ≤ W' → 1 ≤ S' →
      (buildScaleTree r δ' W' S').1 = none →
      let q' := r - δ'
      let w := 2 * S'
      (buildScaleTree r δ' W' S').2 = S' ∧
      w < 4 ^ (q' + 1) * W' * (alpha0 w + 1) ^ 2) ∧
    (∀ δ W S_in : ℕ, δ < r → 1 ≤ W → 1 ≤ S_in →
      let q := r - δ
      let C_q := 2 ^ (36 ^ q)
      let S_out := (buildScaleTree r δ W S_in).2
      1 ≤ S_out ∧ S_out ≤ S_in ∧
      2 * S_out ≤ (max W (max (alphaHierarchy q S_in) C_q)) ^ (6 ^ q)) ∧
    (match buildScaleTreeRoot r P with
     | (none, S_out, M) => M = 0 ∧ S_out = P ∧ (buildScaleTree r 0 1 P).1 = none
     | (some T, S_out, M) =>
       1 ≤ M ∧ ValidScaleTree P r M T ∧
       scaleS T P M = S_out ∧ S_out = (buildScaleTree r 0 1 P).2) := by
  sorry

/-- **Equation `(6.1)`** (`eq:J-final`, Section 6 One-Sided Process Bound via `prop:alpha-star`):
Proved by one pass over the height-`r` tree (`r = α_ω(P)`) of Theorem 6.1 followed by
`prop:alpha-star` inside every remaining leaf block of size `< 2^{216^r}` (with
`C_casc = 18`, `C_pass = 1030`, giving `11 * 1030 + 7 = 11337`). -/
theorem eq_6_J_final (P : ℕ) (hP : 1 ≤ P) (proc : OneSidedProcess P) :
    (proc.J : ℝ) ≤ (11337 : ℝ) * (P : ℝ) * (alphaOmega P : ℝ) := by
  sorry


/-! ## 7. Section 7: Concluding Remarks and the Dyadic Frontier -/

/-- **Proposition 7.1** (`prop:dyadic-collapse`, Dyadic Collapse):
On the dyadic partition `𝒫_0 ≻ ... ≻ 𝒫_M`, every leaf block has size `1`, and every
`proc : OneSidedProcess P` has `ℛ_leaf = ∅`, `ℛ_= = ∅`, `ℛ_int = ℛ_↑ ⊔ ℛ_↓`, and
`J(H) = |ℛ_↑| + |ℛ_↓|`. -/
theorem obs_7_1_dyadic_collapse (P : ℕ) (hP : 1 ≤ P) :
    let M := dyadicScaleCount P
    let chain := dyadicPartitionChain P
    1 ≤ M ∧
    IsNestedPartitionChain P chain ∧
    (∀ ℓ : Fin (M + 1),
      ((chain ℓ).map IntervalBlock.size).foldr max 0 =
        (P + 2 ^ ℓ.val - 1) / 2 ^ ℓ.val) ∧
    (∀ Q ∈ chain (Fin.last M), Q.size = 1) ∧
    (∀ proc : OneSidedProcess P,
      proc.leafRotations chain = ∅ ∧
      proc.sameScaleRotations chain = ∅ ∧
      Disjoint (proc.climbingRotations chain) (proc.descendingRotations chain) ∧
      proc.rInt = proc.climbingRotations chain ∪ proc.descendingRotations chain ∧
      proc.J = (proc.climbingRotations chain).card + (proc.descendingRotations chain).card) := by
  sorry


/-! ## 8. Appendix A: Ackermann and Löb–Wainer Hierarchy Properties -/

/-- **Lemma A.1** (`lem:ack-basic`, Ackermann and Star-Iterate Estimates). -/
theorem lem_A_1_ack_basic :
    ((∀ i j : ℕ, 1 ≤ j → j < ackermann i j) ∧
     (∀ i j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ < j₂ → ackermann i j₁ < ackermann i j₂) ∧
     (∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
       ackermann (i - 1) j ≤ ackermann i j ∧ 2 ^ j ≤ ackermann i j) ∧
     (∀ k : ℕ, 1 ≤ k → 2 ^ k ≤ ackermann k 1) ∧
     (∀ k : ℕ, 4 ≤ k → 2 ^ (2 ^ k) ≤ ackermann k 1) ∧
     (∀ m n : ℕ, 1 ≤ m → m ≤ n → alpha0 m ≤ alpha0 n) ∧
     alpha0 1 = 1 ∧
     (∀ n : ℕ, 2 ≤ n →
       alpha0 n ≤ Nat.clog 2 n ∧ (alpha0 n : ℝ) < Real.logb 2 (n : ℝ) + 1) ∧
     (∀ n : ℕ, 3 ≤ n → alpha0 n < n)) ∧
    ((∀ r k : ℕ, 1 ≤ k → 2 ^ k ≤ ackTower r k) ∧
     (∀ r k₁ k₂ : ℕ, 1 ≤ k₁ → k₁ < k₂ → ackTower r k₁ < ackTower r k₂) ∧
     (∀ r₁ r₂ k : ℕ, 1 ≤ r₁ → r₁ ≤ r₂ → 1 ≤ k → ackTower r₁ k ≤ ackTower r₂ k) ∧
     (∀ r m n : ℕ, 1 ≤ r → 1 ≤ m → m ≤ n → alphaHierarchy r m ≤ alphaHierarchy r n) ∧
     (∀ r n : ℕ, 1 ≤ r → 4 < n → alphaHierarchy r n < n) ∧
     (∀ r k n : ℕ, 1 ≤ r → 1 ≤ k → 1 ≤ n →
       (alphaHierarchy r n ≤ k ↔ n ≤ ackTower r k)) ∧
     (∀ n : ℕ, 1 ≤ n → alphaHierarchy 1 (2 * n) ≤ alphaHierarchy 1 n + 1) ∧
     (∀ r n : ℕ, 1 ≤ r → 1 ≤ n →
       alphaHierarchy r n ≤ alphaHierarchy 1 n ∧
       alphaHierarchy 1 n ≤ Nat.log 2 (Nat.log 2 (n + 16)) + 2 ∧
       (alphaHierarchy 1 n : ℝ) ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 16)) + 2) ∧
     (∀ n : ℕ, 1 ≤ n → alphaOmega n = sInf {r : ℕ | 1 ≤ r ∧ n ≤ ackTower r 2})) ∧
    ((∀ n : ℕ, 1 ≤ n → alpha0 (n + 2) ≤ alpha0 n + 1) ∧
     (∀ m u : ℕ, 1 ≤ m → 1 ≤ u →
       ((fun x : ℕ => alpha0 x + 1)^[m] u) ≤ (alpha0^[m] u) + 2) ∧
     (∀ u : ℕ, 5 ≤ u → alpha0 (2 ^ 20 * u ^ 6) ≤ alpha0 u + 1)) := by
  sorry

/-- **Proposition A.2** (`prop:lob-wainer`, Position in the Löb–Wainer Fast-Growing Hierarchy). -/
theorem prop_A_2_lob_wainer :
    ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      (lobWainerInv lobWainerOmega n ≤ alpha0 n ∧
        alpha0 n ≤ lobWainerInv lobWainerOmega n + 2) ∧
      (alphaHierarchy r n ≤ 3 * lobWainerInv (lobWainerOmegaPlus r) n ∧
        (alphaHierarchy r n : ℝ) / 3 ≤ (lobWainerInv (lobWainerOmegaPlus r) n : ℝ) ∧
        lobWainerInv (lobWainerOmegaPlus r) n ≤ max (alphaHierarchy r n) 2) ∧
      (lobWainerInv lobWainerOmegaTwo n ≤ alphaOmega n + 1 ∧
        alphaOmega n ≤ lobWainerInv lobWainerOmegaTwo n + 2) := by
  sorry


/-! ## 9. Appendix B: Folding and Unfolding Bijection -/

/-- **Lemma B.1** (`lem:fold-steps`, Steps of the Folded and the Unfolded Tree):
Both directions of the folding/unfolding bijection:
(1) `spineFoldTree` and `spineUnfoldTree` are mutual inverses between BSTs and folded
states `(t, b?)` with `rootHasNoRightChild t` and boundary `b?` on `leftSpine t`;
(2) exact per-`POP` rotation identity: `foldedPopPairs (spineFoldTree H)` equals
`popCascadePairs H` for `k = 0` or odd `k`, and drops only the last rotation
`[v_{k-1}, v_k]` when `k ≥ 2` is even;
(3) forward folding `OneSidedPopExec P → OneSidedProcess P` via `spineFoldOpList`;
(4) converse unfolding `OneSidedProcess P → OneSidedPopExec P` via `spineUnfoldOpList`. -/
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
        exec.cPop ≤ P + proc.J) := by
  sorry


/-! ## 10. Appendix C: Cascade Potentials and General Summary Tree -/

/-- **Lemma C.1** (`lem:cascade-potentials`, Potentials for Cascades). -/
theorem lem_C_1_cascade_potentials :
    (∀ {α : Type} [LinearOrder α] (T : BinaryTree α), T.IsBST →
      phiLeftDepth T ≤ Nat.choose T.num_nodes 2 ∧
      (∀ x y : α, x < y → IsRightRotEdge T x y →
        phiLeftDepth (rotateRightEdge T x y) + 1 ≤ phiLeftDepth T) ∧
      (∀ (Δ' k : ℕ) (pairs : List (α × α)), IsGappedRightCascade T Δ' k pairs →
        phiLeftDepth (execRightCascadeBatch T pairs) + k ≤ phiLeftDepth T)) ∧
    (∀ (N Δ' : ℕ), 1 ≤ N →
      let D := Δ' + 2
      ∀ (B : BinaryTree ℕ) (blocks : List IntervalBlock),
        B.IsBST → keyFinset B = Finset.Icc 1 N →
        IsContiguousBlockPartition N blocks →
        (∀ C ∈ blocks, psiBlock C D B ≤ (D + 1) * C.size) ∧
        (∀ u v : ℕ, u < v → IsRightRotEdge B u v →
          ∀ C ∈ blocks, psiBlock C D (rotateRightEdge B u v) ≤ psiBlock C D B) ∧
        (∀ (k : ℕ) (pairs : List (ℕ × ℕ)),
          2 ≤ k → IsGappedRightCascade B Δ' k pairs →
          (∃ (pFirst pLast : ℕ × ℕ) (qMin qMax : Fin blocks.length),
            pairs.head? = some pFirst ∧ pairs.getLast? = some pLast ∧
            qMin < qMax ∧
            pFirst.1 ∈ blocks[qMin].toFinset ∧ pLast.2 ∈ blocks[qMax].toFinset) →
          (∃ p ∈ pairs, ∃ C ∈ blocks, p.1 ∈ C.toFinset ∧ p.2 ∈ C.toFinset) →
          (blocks.map (fun C => psiBlock C D (execRightCascadeBatch B pairs))).sum + 1 ≤
            (blocks.map (fun C => psiBlock C D B)).sum)) := by
  sorry

/-- **Lemma C.2** (`lem:summary-general`, Preorder-`D` Summary Tree for General `D ≥ 1`). -/
theorem lem_C_2_summary_general (N D : ℕ) (hN : 1 ≤ N) (hD : 1 ≤ D)
    (B : BinaryTree ℕ) (hB : B.IsBST) (hkB : keyFinset B = Finset.Icc 1 N)
    (blocks : List IntervalBlock) (hPart : IsContiguousBlockPartition N blocks) :
    (IsLCAClosed B (preorderSummarySet B blocks D : Set ℕ) ∧
     (preorderSummaryBST B blocks D).IsBST ∧
     keyFinset (preorderSummaryBST B blocks D) = preorderSummarySet B blocks D ∧
     (preorderSummarySet B blocks D).card = (blocks.map (fun C => min D C.size)).sum ∧
     (preorderSummarySet B blocks D).card ≤ D * blocks.length) ∧
    (∀ u v : ℕ, u < v → IsRightRotEdge B u v →
      let B' := rotateRightEdge B u v
      RightRotReachable
        (normalizeBST (preorderSummaryBST B blocks D))
        (normalizeBST (preorderSummaryBST B' blocks D)) ∧
      ((∀ C ∈ blocks, ¬ (u ∈ C.toFinset ∧ v ∈ C.toFinset)) →
        preorderSummarySet B' blocks D = preorderSummarySet B blocks D ∧
        (u ∈ preorderSummarySet B blocks D ∧ v ∈ preorderSummarySet B blocks D →
          IsRightRotEdge (preorderSummaryBST B blocks D) u v ∧
          preorderSummaryBST B' blocks D =
            rotateRightEdge (preorderSummaryBST B blocks D) u v) ∧
        (¬ (u ∈ preorderSummarySet B blocks D ∧ v ∈ preorderSummarySet B blocks D) →
          preorderSummaryBST B' blocks D = preorderSummaryBST B blocks D))) := by
  sorry


/-! ## 11. Appendix D: Previous Rotation of the Same Key -/

/-- **Lemma D.1** (`lem:prev-rotation`, The Previous Rotation of the Same Key):
Fewer than `4 P` basic rotations (`|mBase| ≤ 2 P + kRot < 4 P`), and on non-basic rotations
`e = (x, y, z)` the backward pair `e_L = (x, w₁, y)`, `e_R = e_L⁺ = (y, w₂, z')` satisfies
`w₁ < y < w₂ < z' ≤ z` (`(eR e).z ≤ e.z`) with both `e ↦ e_L` and `e ↦ e_R` injective. -/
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
  sorry

end
