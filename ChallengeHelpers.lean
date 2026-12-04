module

public import Challenge.HelperDefinitions

/-!
# Helper Theorems Blueprint (`ChallengeHelpers` — `main_v3.tex`)

This module states all **34** intermediate Propositions, Lemmas, Facts, Observations,
Warm-Up bounds, and reduction Theorems of `main_v3.tex` across Sections 1–7 and
Appendices A & C, numbered and ordered identically to `main_v3.tex`:

* **Section 1**: `prop_1_2_omega_properties` (Proposition 1.2, incl. `x = 0` convention);
* **Section 2 (Warm-Up)**: `warmup_pettie_alpha_star` (Eq. line 521, `O(P · α*(P))`),
  `warmup_height1_flat_bound` (height-1 flat loop, `O(P · α**(P))`), and
  `warmup_reset_trace_r2` (Figure `fig:reset-trace`, exact height-2 reset trace);
* **Section 3**: `thm_3_2_mod1_reduction` (Theorem 3.2, explicit `C_red = 11`),
  `fact_3_3_bst_projection` (Fact 3.3), and `lem_3_4_cascade_equiv` through
  `lem_3_8_folded_laws` (Lemmas 3.4–3.8);
* **Section 4**: `thm_4_1_mod2_cascade` (Theorem 4.1), `prop_4_2_right_reach`
  (Proposition 4.2), and `lem_4_3_preorder_global` (Lemma 4.3);
* **Section 5**: `thm_5_2_mod3_pass` (Theorem 5.2), `obs_5_3_scale_floor`
  (Observation 5.3), `lem_5_4_tree_weights` (Lemma 5.4), `fact_5_5_ultrametric`
  (Fact 5.5), and `lem_5_6_bucket_leaf` through `lem_5_14_bucket_down` (Lemmas 5.6–5.14);
* **Section 6**: `thm_6_1_mod4_contraction` (Theorem 6.1, explicit `C₀ = 6`),
  `obs_6_2_build_valid` (Observation 6.2), and `lem_6_3_build_scale_tree` (Lemma 6.3);
* **Section 7**: `obs_7_1_dyadic_collapse` (Observation 7.1);
* **Appendix A**: `lem_A_1_ack_basic` (Lemma A.1, incl. `A_k(1) ≥ 2^{2^k}` for `k ≥ 4`) and
  `prop_A_2_lob_wainer` (Proposition A.2);
* **Appendix C**: `lem_C_1_cascade_potentials` (Lemma C.1).

The paper's main result (`thm_1_3_main`, Theorem 1.3) and the standalone benchmark
statement (`deque_ordinal_omega_ackermann_bound`) are specified in the minimal root
challenge file `ChallengeMain.lean`.

Note on symbol mapping between `main_v3.tex` and `Challenge/HelperDefinitions.lean`:
`N_ℓ ↔ scaleS`, `X_p ↔ subblock1 subs p`, `O_τ ↔ toL2Tree`, `Δ ↔ Δ'`,
`Θ_q ↔ 2 ^ (36 ^ q)`, `ℛ_leaf ↔ bLeaf`, `ℛ_↑ ↔ b1`, `ℛ_↓ ↔ b2`, `ℛ_= ↔ b3`,
`ℛ_=^{in} ↔ b3Intra`, `ℛ_=^{exit} ↔ b3Exit`, `ℛ_=^{act} ↔ b3ExitAct`,
`ℛ_=^{post} ↔ b3ExitPost`, `Sink_↑ ↔ s1Set`, `Sink_↓ ↔ s2Set`,
`Entry ↔ eEnter`, `ℰ_{X,p} ↔ vXp`, and `Lead_{X,p} ↔ leadExitSet`.
-/

public section

open SplayTree


/-! ## 1. Section 1: Growth Rate and Convention Invariance of `α_ω` -/

/-- **Proposition 1.2** (`prop:omega-properties`, Growth Rate and Convention Invariance):
With the standing convention `α_0(0) = α_r(0) = α_ω(0) = 1`: `α_ω` is non-decreasing on all
`x ≥ 0`, equals `1` for all `x ≤ A_4(1) = A_2(16) > 2^65536`, diverges to `∞`, satisfies
`α_ω(x) < log_2 α_r(x)` (`2^{α_ω(x)} < α_r(x)`) eventually and `α_ω(x) = o(α_r(x))` for every
fixed `r ≥ 1`, and satisfies `α̃_{ω,diag}(x) - 1 ≤ α_ω(x) ≤ α̃_{ω,diag}(x) + 2` for every
`x ≥ 1`. -/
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


/-! ## 2. Section 2: Warm-Up — How Weighted Resets Beat `α` and `α*` -/

/-- **Section 2 Warm-Up (First Victory, Pettie's `α*` without Davenport–Schinzel):**
Iterating the single-leaf (`r = 1, M = 1`) scale-tree contraction pass (`thm:mod3-pass`)
gives `J(H̃) ≤ C_pass (α_1(P) + 1) P + 7 P` for every folded `POP` process `H̃` of size `P ≥ 1`. -/
theorem warmup_pettie_alpha_star :
    ∃ C_pass : ℝ, 0 < C_pass ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
        (proc.J : ℝ) ≤
          C_pass * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 7 * (P : ℝ) := by
  sorry

/-- **Section 2 Warm-Up (Second Victory, Flat Multi-Scale Loop `α**`):**
Repeating height-`1` flat multi-scale passes compresses `P ↦ poly(α*(P))` and yields
`J(H̃) = O(P · α_2(P))` for every folded `POP` process `H̃` of size `P ≥ 1`. -/
theorem warmup_height1_flat_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
        (proc.J : ℝ) ≤ C * (P : ℝ) * (alphaHierarchy 2 P : ℝ) := by
  sorry

/-- **Section 2 Warm-Up (Figure `fig:reset-trace`, Exact Weight Reset at Height `r = 2`):**
Starting from `P = A_m(1)` with `m = A_6(1) - 1`, under `ν_1` (`c_1 = 1`, weight `4`):
leaf `ℓ = 1` (`c_2 = 1`, `w_1 = 16`) yields `i_1 = A_6(1) + 1`, `N_1 = 16 (A_6(1) + 1)^2 ≤ P/2`;
leaf `ℓ = 2` (`c_2 = 2`, `w_2 = 64`) yields `i_2 = 8`, `N_2 = 4096 ≤ N_1/2`;
candidate `c_2 = 3` (`w = 144`, `i_cand = 5`) stalls with `N_cand = 144 · 25 = 3600 > 2048 = N_2/2`;
opening sibling `ν_2` (`c_1 = 2`, weight `16`) resets `c_2 = 1` (`w_3 = 64`), succeeding with
`N_3 = 64 · 25 = 1600 ≤ 2048` and yielding a valid height-`2` scale tree on `3` leaves. -/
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


/-! ## 3. Section 3: Global Reduction to the Folded `POP` Process -/

/-- **Theorem 3.2** (`thm:mod1-reduction`, Reduction to the Folded `POP` Process):
For every `n`-node BST `init : BST α` and every valid `m`-operation deque execution `ops`
with `d_L = popCount ops` and `d_R = ejectCount ops`, there exist folded `POP` processes
`H̃_L` of size `d_L` and `H̃_R` of size `d_R` (`J(∅) = 0` when a deletion count is `0`)
such that `Rot(T_0, σ) ≤ 2 J(H̃_L) + 2 J(H̃_R) + 11 (n + m)`. -/
theorem thm_3_2_mod1_reduction :
    ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes = n →
      ValidDequeSeq init.tree ops →
      ∃ (HL : FoldedPopProcess (popCount ops)) (HR : FoldedPopProcess (ejectCount ops)),
        dequeSequenceCost init.tree ops ≤
          2 * (HL.J : ℝ) + 2 * (HR.J : ℝ) + 11 * ((n : ℝ) + (m : ℝ)) := by
  sorry

/-- **Fact 3.3** (`lem:projection-stub`, BST Projection Under Rotations and Splicing):
`LCA`-closed subsets `𝒦` induce valid BSTs `T|_𝒦` on `V(T) ∩ 𝒦`, commute with single rotations
`[x, y]` whenever `𝒦` stays `LCA`-closed in `T'`, and commute with splicing out `min V(T)` or
`max V(T)` while preserving `LCA`-closure. -/
theorem fact_3_3_bst_projection {α : Type} [LinearOrder α]
    (t : BinaryTree α) (S : Set α) (ht : t.IsBST) (hLCA : IsLCAClosed t S) :
    ((restrictTree t S).IsBST ∧ ∀ v : α, v ∈ restrictTree t S ↔ v ∈ t ∧ v ∈ S) ∧
    -- Part (1): single rotation `[x, y]`
    (∀ x y : α, IsSingleRotEdge t x y →
      let t' := rotateEdge t x y
      IsLCAClosed t' S →
        (x ∈ S ∧ y ∈ S →
          IsSingleRotEdge (restrictTree t S) x y ∧
            restrictTree t' S = rotateEdge (restrictTree t S) x y) ∧
        (¬ (x ∈ S ∧ y ∈ S) → restrictTree t' S = restrictTree t S)) ∧
    -- Part (2): extremum splicing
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

/-- **Lemma 3.4** (`lem:cascade-equiv`, Cascade Equivalence of `POP` and `EJECT`):
On any non-empty BST `t`, `POP` performs `k = |LS(t)| - 1` single rotations and produces the
exact same BST as `popCascade t` (splicing out `v_0 = min V(t)` and executing `⌊k / 2⌋`
vertex-disjoint right single rotations `[v_{2j-1}, v_{2j}]`), and symmetrically for `EJECT` and
`ejectCascade t`. -/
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

/-- **Lemma 3.5** (`lem:nested-keys`, Offline Three-Way Key Assignment):
Every valid `m`-operation deque sequence `(init, ops)` on an `n`-node BST admits an offline
three-way real key assignment `V_L ⊔ V_M ⊔ V_R` (`L_m < R_m`) preserving all BST shapes and
rotation costs, with `|V_L| = d_L` in chronological `POP` order, `|V_M| = n + m - 2d` surviving
in `T_m`, `|V_R| = d_R` in reverse `EJECT` order, and `V_L < V_M < V_R`. -/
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

/-- **Lemma 3.6** (`lem:spine-accounting`, Joint Spine Potential Accounting):
Across `(init, ops)` under any `ThreeWayKeyAssignment`:
(1) `Rot(T_0, σ) ≤ 2 C_POP(U) + 2 C_EJECT(W) + 9 (n + m)`;
(2) `EJECT` steps induce at most `max(0, 2 d_L - 2)` left rotations along `RS(U_t)`, and
`POP` steps induce at most `max(0, 2 d_R - 2)` right rotations along `LS(W_t)`. -/
theorem lem_3_6_spine_accounting {α : Type} [LinearOrder α] (n m : ℕ)
    (init : BST α) (ops : Fin m → DequeOp α)
    (hn : init.tree.num_nodes = n) (hValid : ValidDequeSeq init.tree ops)
    (asn : ThreeWayKeyAssignment init ops) :
    -- Part (1)
    dequeSequenceCost init.tree ops ≤
      2 * (asn.cPopU : ℝ) + 2 * (asn.cEjectW : ℝ) + 9 * ((n : ℝ) + (m : ℝ)) ∧
    -- Part (2)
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

/-- **Lemma 3.7** (`lem:emptying-sim`, Emptying One-Sided Simulation & Spine-Folding Bijection):
(1) Any `n_0`-node BST on `{1, ..., P}` can be built from `∅` using `n_0` `PUSH` steps,
`n_0 - |RS(H_init)|` root left rotations (`[b_2, b_1]`), and `0` `POP` steps;
(2) Whenever `P := d_L ≥ 1`, relabeling `V_L` in deletion order yields `H_L : OneSidedPopExec P`
with `C_POP(H_L) = C_POP(U)` and `K_L ≤ 2 P - 2 < 2 P`;
(3) Spine folding `spineFoldTree` (`eq:cpop-folded`) is inverted by `spineUnfoldTree` on BSTs
and maps any `H : OneSidedPopExec P` (`P ≥ 1`) to a `FoldedPopProcess P` `H̃` with
`C_POP(H) ≤ P + J(H̃)`. -/
theorem lem_3_7_emptying_sim :
    -- Part (1): Reverse-spine initialization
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
    -- Part (2): Emptying one-sided simulation of `U_t`
    (∀ {α : Type} [LinearOrder α] {m : ℕ} (init : BST α) (ops : Fin m → DequeOp α)
       (asn : ThreeWayKeyAssignment init ops),
      ValidDequeSeq init.tree ops → 1 ≤ popCount ops →
      ∃ HL : OneSidedPopExec (popCount ops),
        HL.cPop = asn.cPopU ∧ HL.kL ≤ 2 * popCount ops - 2 ∧ HL.kL < 2 * popCount ops) ∧
    -- Part (3): Spine-folding bijection and `eq:cpop-folded`
    ((∀ H : BinaryTree ℕ, H.IsBST →
        (spineFoldTree H).1.IsBST ∧
        keyFinset (spineFoldTree H).1 = keyFinset H ∧
        spineUnfoldTree (spineFoldTree H).1 (spineFoldTree H).2 = H) ∧
     (∀ (P : ℕ), 1 ≤ P → ∀ exec : OneSidedPopExec P,
        exec.kL ≤ 2 * P - 2 ∧
        ∃ proc : FoldedPopProcess P,
          proc.steps = spineFoldOpList .nil exec.steps ∧
          (∀ τ : ℕ, τ ≤ exec.steps.length → proc.stateAt τ = spineFoldTree (exec.treeAt τ)) ∧
          exec.cPop ≤ P + proc.J)) := by
  sorry

/-- **Lemma 3.8** (`lem:folded-laws`, Three Structural Laws of a Folded `POP` Process `(H̃, O_τ)`):
For every folded `POP` process `proc : FoldedPopProcess P` of size `P ≥ 1`:
(1) `postorder(O_τ)` on `V_τ` equals `in-order(H̃_τ)`, `v < π_τ(v)`, right rotations `[x, y]`
update only `π(x) : y ↦ z` while `π_τ(v)` is non-decreasing and `O_τ`-ancestors shrink;
(2) `LS(H̃_τ)` partitions `V_τ` into `[u_i, u_{i+1} - 1]`, and after `e = (x, y, z) ∈ ℛ_int(H̃)`
at `POP(s)`, zero keys `> x` are inserted and `(x, z) ∩ LS(H̃_τ) = ∅` throughout `[s⁺, x⁻]`;
(3) `|ℳ_base| ≤ 2 P + K_rot < 4 P`, and on `ℛ_int(H̃) \ ℳ_base` the backward adjacent pair
`e_L = (x, w_1, y), e_R = e_L⁺ = (y, w_2, z')` satisfies global injectivity of both
`e ↦ e_L` and `e ↦ e_R`. -/
theorem lem_3_8_folded_laws (P : ℕ) (hP : 1 ≤ P) (proc : FoldedPopProcess P) :
    -- Part (1): Postorder and parent monotonicity
    ((∀ τ : ℕ, τ ≤ proc.steps.length →
        (proc.treeAt τ).IsBST ∧
        keyFinset (proc.treeAt τ) ⊆ Finset.Icc 1 P ∧
        postorderL2OnV (proc.treeAt τ) = (proc.treeAt τ).toKeyList ∧
        ∀ v ∈ proc.treeAt τ, v < foldedParent P (proc.treeAt τ) v) ∧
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
    -- Part (2): Spine interval partition and `(x, z)` interval-freezing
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
          ∀ w ∈ leftSpine (proc.treeAt τ), ¬ (e.x < w ∧ w < e.z)))) ∧
    -- Part (3): Backward adjacent-pair injectivity
    (proc.mBase ⊆ proc.rInt ∧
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
         e.y < (eR e).y ∧ (eR e).y < (eR e).z) := by
  sorry


/-! ## 4. Section 4: Bounded-Gap Right Cascades -/

/-- **Theorem 4.1** (`thm:mod2-cascade`, Bounded-Gap Right-Cascade Bound):
There exists an absolute constant `C_casc > 0` such that for all `i ≥ 1`, `Δ ≥ 0`, and
`1 ≤ N ≤ A_i(1)`, every pure-right-rotation trajectory on an `N`-node BST executes at most
`C_casc (Δ + 1) N` `Δ`-gapped right `(2i)`-cascades.
(In `main_v3.tex`, the proof attains `C_casc = 18`; the verified Lean proof in
`Solution/Cascades.lean` witnesses `C_casc = 32`.) -/
theorem thm_4_1_mod2_cascade :
    ∃ C_casc : ℝ, IsCascadeBoundConst C_casc := by
  sorry

/-- **Proposition 4.2** (`prop:right-reach`, Tamari Right-Reach Characterization):
On `{1, ..., n}` (`n ≥ 1`), BST `t₂` is reachable from BST `t₁` by zero or more right single
rotations if and only if `R_{t₁}(v) ≤ R_{t₂}(v)` for every `v ∈ {1, ..., n}`. -/
theorem prop_4_2_right_reach (n : ℕ) (hn : 1 ≤ n) (t₁ t₂ : BinaryTree ℕ)
    (ht₁ : t₁.IsBST) (ht₂ : t₂.IsBST)
    (hk₁ : keyFinset t₁ = Finset.Icc 1 n) (hk₂ : keyFinset t₂ = Finset.Icc 1 n) :
    RightRotReachable t₁ t₂ ↔ ∀ v ∈ Finset.Icc 1 n, rightReach t₁ v ≤ rightReach t₂ v := by
  sorry

/-- **Lemma 4.3** (`lem:preorder-global`, Preorder-`D` Summary BST Simulation):
(1) `𝒢(B)` is `LCA`-closed in `B` with `|𝒢(B)| = ∑_q min(D, |C_q|) ≤ D K`, so `G(B) = B|_{𝒢(B)}`
is a valid BST on `𝒢(B)`;
(2) Under any right single rotation `[u, v]` on `B`, `normalizeBST (G(B'))` is reachable from
`normalizeBST (G(B))` by right single rotations, and inter-block rotations preserve `𝒢` while
acting directly as `[u, v]` (when `u, v ∈ 𝒢(B)`) or a no-op (otherwise) on `G(B)`. -/
theorem lem_4_3_preorder_global (N D : ℕ) (hN : 1 ≤ N) (hD : 1 ≤ D)
    (B : BinaryTree ℕ) (hB : B.IsBST) (hkB : keyFinset B = Finset.Icc 1 N)
    (blocks : List IntervalBlock) (hPart : IsContiguousBlockPartition N blocks) :
    -- Part (1)
    (IsLCAClosed B (preorderSummarySet B blocks D : Set ℕ) ∧
     (preorderSummaryBST B blocks D).IsBST ∧
     keyFinset (preorderSummaryBST B blocks D) = preorderSummarySet B blocks D ∧
     (preorderSummarySet B blocks D).card = (blocks.map (fun C => min D C.size)).sum ∧
     (preorderSummarySet B blocks D).card ≤ D * blocks.length) ∧
    -- Part (2)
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


/-! ## 5. Section 5: The Multi-Scale Contraction Pass -/

/-- **Theorem 5.2** (`thm:mod3-pass`, Scale-Tree Contraction Pass and Bisection Bound):
There exists an absolute constant `C_pass > 0` (independent of `P, r, M, 𝒯`) such that for every
folded `POP` process `H̃` of size `P ≥ 1`:
(1) For every `r ≥ 1` and every `ValidScaleTree P r M T` (`M ≥ 1`; the empty `M = 0` case is
trivial with `H̃^(Q) := H̃`), leaf subprocesses `{H̃^(Q)}_{Q ∈ 𝒫_M}` of sizes `1 ≤ |Q| < 2 N_M`
with `∑ |Q| = P` satisfy `J(H̃) ≤ C_pass r P + ∑_Q J(H̃^(Q))`;
(2) Elementary bisection gives `J(H̃) ≤ P max(0, ⌈log_2 P⌉ - 1)`. -/
theorem thm_5_2_mod3_pass :
    ∃ C_pass : ℝ, 0 < C_pass ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
        -- Part (1): Scale-tree contraction pass
        (∀ (r M : ℕ) (T : ScaleTree), ValidScaleTree P r M T →
          let leaves := scaleTreePartitionChain T P M (Fin.last M)
          (∀ Q ∈ leaves, 1 ≤ Q.size ∧ Q.size < 2 * scaleS T P M) ∧
          (leaves.map IntervalBlock.size).sum = P ∧
          ∃ subProcs : (Q : IntervalBlock) → Q ∈ leaves → FoldedPopProcess Q.size,
            (proc.J : ℝ) ≤
              C_pass * (r : ℝ) * (P : ℝ) +
                ((leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum : ℝ)) ∧
        -- Part (2): Elementary bisection bound (`Nat.clog 2 P - 1 = max(0, ⌈log_2 P⌉ - 1)`)
        proc.J ≤ P * (Nat.clog 2 P - 1) := by
  sorry

/-- **Observation 5.3** (`obs:scale-floor`, Minimum Scale Floors):
At every valid scale `ℓ ∈ {1, ..., M}` of a `ValidScaleTree P r M T`, we have
`i_ℓ ≥ 5`, `w_ℓ ≥ 4`, `N_ℓ ≥ 25 w_ℓ ≥ 100`, and `N_{ℓ-1} ≥ 2 N_ℓ ≥ 200`. -/
theorem obs_5_3_scale_floor (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ M →
      5 ≤ scaleI T P ℓ ∧
      4 ≤ leafWeight T ℓ ∧
      25 * leafWeight T ℓ ≤ scaleS T P ℓ ∧
      100 ≤ scaleS T P ℓ ∧
      2 * scaleS T P ℓ ≤ scaleS T P (ℓ - 1) ∧
      200 ≤ scaleS T P (ℓ - 1) := by
  sorry

/-- **Lemma 5.4** (`lem:tree-weights`, Height-Independent Weight Convergence):
For every `ValidScaleTree P r M T`, `∑_{ℓ=1}^M 1 / w_ℓ < 1 / 2`, the per-depth internal-node
sum satisfies `∑_{ν ∈ 𝒯_int, δ(ν) = δ} 1 / w(ν) ≤ 2^{-δ}` (including `δ = 0`, strict for
`δ ≥ 1`), `∑_{ν ∈ 𝒯_int} 1 / w(ν) < 2`, and `Σ_𝒯 < P / 50`. -/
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

/-- **Fact 5.5** (`fact:ultrametric`, Ultrametric Identity):
For any nested chain `𝒫_0 ≻ ... ≻ 𝒫_M` of contiguous-interval partitions of `{1, ..., P}`
and every triple `1 ≤ a < b < c ≤ P`, `sep(a, c) = min(sep(a, b), sep(b, c))`. -/
theorem fact_5_5_ultrametric {M : ℕ} (P : ℕ)
    (chain : Fin (M + 1) → List IntervalBlock)
    (hChain : IsNestedPartitionChain P chain)
    (a b c : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ P) :
    partSepScale P chain a c =
      min (partSepScale P chain a b) (partSepScale P chain b c) := by
  sorry

/-- **Lemma 5.6** (`lem:bucket-leaf`, Intra-Leaf Projection `ℛ_leaf`):
For any nested contiguous-interval partition chain `𝒫_0 ≻ ... ≻ 𝒫_M` of `{1, ..., P}`,
`|ℛ_leaf^pre| ≤ P`, `|ℛ_leaf^exit| ≤ P`, and leaf subprocesses `{H̃^(Q)}_{Q ∈ 𝒫_M}` satisfy
`|ℛ_leaf| = |ℛ_leaf^pre| + |ℛ_leaf^exit| + |ℛ_leaf^act| ≤ 2 P + ∑_Q J(H̃^(Q))`. -/
theorem lem_5_6_bucket_leaf {M : ℕ} (P : ℕ) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock)
    (hChain : IsNestedPartitionChain P chain) :
    let leaves := chain (Fin.last M)
    (bLeafPre P proc chain).card ≤ P ∧
    (bLeafExit P proc chain).card ≤ P ∧
    (bLeaf P proc chain).card =
      (bLeafPre P proc chain).card + (bLeafExit P proc chain).card +
        (bLeafAct P proc chain).card ∧
    (leaves.map IntervalBlock.size).sum = P ∧
    (∀ Q ∈ leaves, 1 ≤ Q.size) ∧
    ∃ subProcs : (Q : IntervalBlock) → Q ∈ leaves → FoldedPopProcess Q.size,
      (bLeafAct P proc chain).card =
        (leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum ∧
      (bLeaf P proc chain).card ≤
        2 * P + (leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum := by
  sorry

/-- **Lemma 5.7** (`lem:bucket-b1`, Climbing Rotations `ℛ_↑` and Height-Free External Entries):
`Sink_↑ ⊆ ℛ_↑` satisfies `|Sink_↑| ≤ P + 2 Σ_𝒯 < (26 / 25) P < 2 P`,
(1) `|ℛ_↑| ≤ r (|Sink_↑| + |ℛ_leaf^pre|) < (51 / 25) r P < 3 r P`, and
(2) `|Entry| ≤ |Sink_↑| + |ℛ_leaf^pre| < (51 / 25) P < 3 P`, independently of `r, M, 𝒯`. -/
theorem lem_5_7_bucket_up (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    let s1 := s1Set P T proc chain
    let ee := eEnter P T proc chain
    let lpre := bLeafPre P proc chain
    s1 ⊆ b1 P proc chain ∧
    s1.card ≤ P + 2 * sigmaScaleTree T chain ∧
    (s1.card : ℝ) < (26 : ℝ) / 25 * (P : ℝ) ∧
    s1.card < 2 * P ∧
    -- Part (1)
    (b1 P proc chain).card ≤ r * (s1.card + lpre.card) ∧
    ((b1 P proc chain).card : ℝ) < (51 : ℝ) / 25 * (r : ℝ) * (P : ℝ) ∧
    (b1 P proc chain).card < 3 * r * P ∧
    -- Part (2)
    ee.card ≤ s1.card + lpre.card ∧
    (ee.card : ℝ) < (51 : ℝ) / 25 * (P : ℝ) ∧
    ee.card < 3 * P := by
  sorry

/-- **Lemma 5.8** (`lem:bucket-b3-intra`, Same-Scale Intra-Block Bound `ℛ_=^{in}`):
`|ℛ_=^{in}| ≤ 2 P + K_rot + |Entry| < (151 / 25) P < 7 P`, independently of `r, M, 𝒯`. -/
theorem lem_5_8_bucket_eq_intra (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    (b3Intra P proc chain).card ≤ 2 * P + proc.kRot + (eEnter P T proc chain).card ∧
    ((b3Intra P proc chain).card : ℝ) < (151 : ℝ) / 25 * (P : ℝ) ∧
    (b3Intra P proc chain).card < 7 * P := by
  sorry

/-- **Lemma 5.9** (`lem:b3-post`, Step 1: Post-Depletion Exits `ℛ_=^{post}`):
Across all scales `1 ≤ ℓ ≤ M`, `|ℛ_=^{post}| ≤ K_L < 2 P`. -/
theorem lem_5_9_eq_post (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    (b3ExitPost P proc chain).card ≤ proc.kL ∧ proc.kL < 2 * P := by
  sorry

/-- **Lemma 5.10** (`lem:b3-escape`, Step 2: Unique Scale per Key and Secondary-Exit Reduction):
There exists `A_esc ⊆ ℛ_=^{act}` of size `|A_esc| < 18 P` (hence `< 20 P`, as rounded in
`main_v3.tex`), independent of `r, M, 𝒯`, with
`|ℛ_=^{act}| ≤ 2 ∑_{ℓ, X, p} |Lead_{X,p}| + |A_esc|`. -/
theorem lem_5_10_eq_escape (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    let leadSum := ∑ ℓ : Fin M,
      ((chain ℓ.castSucc).map (fun X =>
        let subs := childSubblocks (chain ℓ.succ) X
        ∑ p ∈ Finset.Icc 1 (subs.length - 1),
          (leadExitSet P proc chain (ℓ.val + 1) X p).card)).sum
    ∃ A_esc : Finset InternalPopRot,
      A_esc ⊆ b3ExitAct P proc chain ∧
      A_esc.card < 18 * P ∧
      A_esc.card < 20 * P ∧
      (b3ExitAct P proc chain).card ≤ 2 * leadSum + A_esc.card := by
  sorry

/-- **Lemma 5.11** (`lem:b3-quotient`, Step 3: Cartesian Extension `H̃*` and Block-Root Summary
BST `Ĝ_X`):
For each scale `ℓ ∈ {1, ..., M}`, parent block `X ∈ 𝒫_{ℓ-1}` (`K_X ≥ 2`), and `1 ≤ p ≤ K_X - 1`:
`G^(p)(τ) = phaseSummaryBST P proc chain ℓ X p τ` is a `(K_X - p)`-node BST on `{p + 1, ..., K_X}`
evolving purely by right single rotations across `τ ∈ [L_p⁻, L_{p+1}⁻]`, such that
(1) every `e = (x, y, z) ∈ ℰ_{X, p}` (`x ∈ X_b, y ∈ X_q`) at `POP(s)` rotates `[b, q]` right along
`LS(G^(p)(s⁻))`, and
(2) embedding `G^(p)` via `topEmbedPhase p` onto `{2, ..., K_X}` concatenates all pure-right-rotation
phase trajectories sequentially into a single pure-right-rotation trajectory on `(K_X - 1)`-node
BST `Ĝ_X`. -/
theorem lem_5_11_eq_quotient (P r M : ℕ) (T : ScaleTree)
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
      -- Part (1): `e ∈ ℰ_{X, p}` executes `[b, q]` along `LS(G^(p)(s⁻))`
      (∀ e ∈ vXp P proc chain ℓ_val X p,
        let b := subblockIndex1 subs e.x
        let q := subblockIndex1 subs e.y
        let Gs := phaseSummaryBST P proc chain ℓ_val X p e.stepIdx
        let GsNext := phaseSummaryBST P proc chain ℓ_val X p (e.stepIdx + 1)
        p + 1 ≤ b ∧ b < q ∧ q ≤ K_X ∧
        b ∈ leftSpine Gs ∧ q ∈ leftSpine Gs ∧
        IsRightRotEdge Gs b q ∧
        RightRotReachable (rotateRightEdge Gs b q) GsNext)) ∧
    -- Part (2): Phase concatenation on `Ĝ_X` via `topEmbedPhase`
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
          topEmbedPhase p (traj.foldl RightCascadeTrajStep.step G))) := by
  sorry

/-- **Lemma 5.12** (`lem:b3-gaps`, Step 4: Spine Runs and Gap-Witness Sets):
On `G_0 = G^(p)(L_p⁻)` with `Π_0 = LS(G_0) = (c_1 < ... < c_m)` and `G_end = G^(p)(τ_empty(p))`:
`ℱ_p ⊆ {c_1, ..., c_{m-1}}`,
(1) maximal contiguous runs `c_a < ... < c_b` of `ℱ_p` on `Π_0` have `s(c_b) < ... < s(c_a)` and
`R_{G_end}(c_t) ≥ R_{G_0}(c_{b+1})`, and
(2) gap-witness sets `𝒰_ℓ(X, p) ⊆ Π_0 \ ℱ_p` satisfy `|𝒰_ℓ(X, p) ∩ gap| ≥ g - 3 > i_ℓ / 2` for
every consecutive gap of size `g > i_ℓ` and
`∑_ℓ |U_ℓ| ≤ 2 |ℛ_=^{in}| + |Sink_↑| + |ℛ_leaf^pre| + 2 K_L + P < 20 P < 22 P`. -/
theorem lem_5_12_eq_gaps (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    -- Inclusion & Part (1)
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
        (∀ a b : ℕ, a ≤ b → b + 1 < pi0.length →
          (∀ t : ℕ, a ≤ t → t ≤ b → (pi0[t]?).getD 0 ∈ Fp) →
          (a = 0 ∨ (pi0[a - 1]?).getD 0 ∉ Fp) →
          (pi0[b + 1]?).getD 0 ∉ Fp →
          (∀ t : ℕ, a ≤ t → t < b →
            leadPopKey P proc chain ℓ_val X p ((pi0[t + 1]?).getD 0) <
              leadPopKey P proc chain ℓ_val X p ((pi0[t]?).getD 0)) ∧
          (∀ t : ℕ, a ≤ t → t ≤ b →
            rightReach G₀ ((pi0[b + 1]?).getD 0) ≤ rightReach G_end ((pi0[t]?).getD 0)))) ∧
    -- Part (2)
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
            scaleI T P ℓ_val < b - a - 1 →
            let g := b - a - 1
            let gapSet := (Finset.Ioo a b).image (fun t => (pi0[t]?).getD 0)
            g - 3 ≤ (U_witness ℓ X p ∩ gapSet).card ∧
            scaleI T P ℓ_val < 2 * (g - 3)) ∧
      (let totalU := ∑ ℓ : Fin M,
         ((chain ℓ.castSucc).map (fun X =>
           let subs := childSubblocks (chain ℓ.succ) X
           ∑ p ∈ Finset.Icc 1 (subs.length - 1), (U_witness ℓ X p).card)).sum
       totalU ≤ 2 * (b3Intra P proc chain).card + (s1Set P T proc chain).card +
                  (bLeafPre P proc chain).card + 2 * proc.kL + P ∧
       totalU < 20 * P ∧
       totalU < 22 * P)) := by
  sorry

/-- **Lemma 5.13** (`lem:bucket-b3-exit`, Height-Independent Bound on Same-Scale Rotations `ℛ_=`):
For any constant `C_casc > 0` satisfying Theorem 4.1 (`IsCascadeBoundConst C_casc`),
both the sharp twenty-fifths bounds (`< (9 C_casc + 341) P`, `< (9 C_casc + 348) P`) and the
rounded integer bounds of `main_v3.tex` (`< (9 C_casc + 375) P`, `< (9 C_casc + 382) P`,
yielding `< 544 P` when `C_casc ≤ 18`) hold uniformly across all `r, M, 𝒯`. -/
theorem lem_5_13_bucket_eq_exit (C_casc : ℝ) (hCcasc : IsCascadeBoundConst C_casc)
    (P r M : ℕ) (T : ScaleTree) (hValid : ValidScaleTree P r M T)
    (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    (b3 P proc chain).card = (b3Intra P proc chain).card + (b3Exit P proc chain).card ∧
    ((b3Exit P proc chain).card : ℝ) < (9 * C_casc + 341) * (P : ℝ) ∧
    ((b3 P proc chain).card : ℝ) < (9 * C_casc + 348) * (P : ℝ) ∧
    ((b3Exit P proc chain).card : ℝ) < (9 * C_casc + 375) * (P : ℝ) ∧
    ((b3 P proc chain).card : ℝ) < (9 * C_casc + 382) * (P : ℝ) ∧
    (C_casc ≤ 18 → ((b3 P proc chain).card : ℝ) < 544 * (P : ℝ)) := by
  sorry

/-- **Lemma 5.14** (`lem:bucket-b2`, Descending Rotations `ℛ_↓`):
`Sink_↓ ⊆ ℛ_↓` satisfies `|Sink_↓| ≤ P + 2 Σ_𝒯 < (26 / 25) P < 2 P`, and for any `C_casc > 0`
satisfying Theorem 4.1 (`IsCascadeBoundConst C_casc`),
`|ℛ_↓| ≤ P + r (|Sink_↓| + |Entry| + |ℛ_=|)`, giving both `< (9 C_casc + 353) r P` and the
rounded bound `< (9 C_casc + 388) r P` (`< 550 r P` when `C_casc ≤ 18`). -/
theorem lem_5_14_bucket_down (C_casc : ℝ) (hCcasc : IsCascadeBoundConst C_casc)
    (P r M : ℕ) (T : ScaleTree) (hValid : ValidScaleTree P r M T)
    (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    let s2 := s2Set P T proc chain
    s2 ⊆ b2 P proc chain ∧
    s2.card ≤ P + 2 * sigmaScaleTree T chain ∧
    (s2.card : ℝ) < (26 : ℝ) / 25 * (P : ℝ) ∧
    s2.card < 2 * P ∧
    (b2 P proc chain).card ≤
      P + r * (s2.card + (eEnter P T proc chain).card + (b3 P proc chain).card) ∧
    ((b2 P proc chain).card : ℝ) < (9 * C_casc + 353) * (r : ℝ) * (P : ℝ) ∧
    ((b2 P proc chain).card : ℝ) < (9 * C_casc + 388) * (r : ℝ) * (P : ℝ) ∧
    (C_casc ≤ 18 → ((b2 P proc chain).card : ℝ) < 550 * (r : ℝ) * (P : ℝ)) := by
  sorry


/-! ## 6. Section 6: Building Height-`r` Scale Trees (`BuildScaleTree`) -/

/-- **Theorem 6.1** (`thm:mod4-contraction`, Scale-Tree Contraction Bound):
For all integers `P ≥ 1` and `r ≥ 1`, either `2 P < (max(α_r(P), 2^{36^r}))^{6^r}` already
(the empty scale tree `M = 0`), or there exists `ValidScaleTree P r M T` with
`2 N_M ≤ (max(α_r(P), 2^{36^r}))^{6^r}` so every leaf block has size strictly less than
`(max(α_r(P), 2^{36^r}))^{6^r}`. In particular:
(1) at `r = α_ω(P)`, every leaf block has size `< 2^{216^r}`;
(2) at `r = 1`, every leaf block has size `< max(α_1(P), 2^{36})^6`. -/
theorem thm_6_1_mod4_contraction :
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
  sorry

/-- **Observation 6.2** (`obs:build-valid`, Termination and Validity of `BuildScaleTree`):
At the root call `buildScaleTreeRoot r P`: if `τ_root = none` (`EMPTY`) then `M = 0` and
`N_out = P`; otherwise `τ_root = some T` gives a valid height-`r` scale tree on `M` leaves
with `1 ≤ M ≤ ⌊log_2 P⌋`, every leaf sitting at exact depth `r`, `N_M = N_out`, and
`16 ≤ N_ℓ ≤ N_{ℓ-1} / 2` for every `ℓ ∈ {1, ..., M}`. -/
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
  sorry

/-- **Lemma 6.3** (`lem:build-scale-tree`, Empty-Return and Degree-`6` Contraction):
With `Θ_q := 2^{36^q}` (`1 ≤ q ≤ r`):
(1) Any empty return `(none, N_in) = buildScaleTree r δ' W' N_in` (`q' = r - δ'`) satisfies
`2 N_in < 4^{q'+1} W' (α_0(2 N_in) + 1)^2`;
(2) Every call `(τ?, N_out) = buildScaleTree r δ W N_in` (`q = r - δ`) satisfies
`1 ≤ N_out ≤ N_in` and `2 N_out ≤ (max(W, α_q(N_in), 2^{36^q}))^{6^q}`, and a non-empty root
call `buildScaleTreeRoot r P = (some T, N_out, M)` produces `ValidScaleTree P r M T` with
`N_M = N_out`. -/
theorem lem_6_3_build_scale_tree (r P : ℕ) (hr : 1 ≤ r) (hP : 1 ≤ P) :
    -- Part (1): Empty-return bound
    (∀ δ' W' S' : ℕ, δ' < r → 1 ≤ W' → 1 ≤ S' →
      (buildScaleTree r δ' W' S').1 = none →
      let q' := r - δ'
      let w := 2 * S'
      (buildScaleTree r δ' W' S').2 = S' ∧
      w < 4 ^ (q' + 1) * W' * (alpha0 w + 1) ^ 2) ∧
    -- Part (2): Degree-6 contraction and root structural validity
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


/-! ## 7. Section 7: Concluding Remarks and the Dyadic Frontier -/

/-- **Observation 7.1** (`prop:dyadic-collapse`, Dyadic Collapse):
On the dyadic partition `𝒫_0 ≻ ... ≻ 𝒫_M` (`M = ⌈log_2 max(P, 2)⌉`), `max_{X ∈ 𝒫_ℓ} |X| = ⌈P / 2^ℓ⌉`
for `0 ≤ ℓ ≤ M`, every leaf block `Q ∈ 𝒫_M` has `|Q| = 1`, and every `proc : FoldedPopProcess P`
has `ℛ_leaf = ∅`, `ℛ_= = ∅`, `ℛ_int(H̃) = ℛ_↑ ⊔ ℛ_↓`, and `J(H̃) = |ℛ_↑| + |ℛ_↓|`. -/
theorem obs_7_1_dyadic_collapse (P : ℕ) (hP : 1 ≤ P) :
    let M := dyadicScaleCount P
    let chain := dyadicPartitionChain P
    1 ≤ M ∧
    IsNestedPartitionChain P chain ∧
    (∀ ℓ : Fin (M + 1),
      ((chain ℓ).map IntervalBlock.size).foldr max 0 =
        (P + 2 ^ ℓ.val - 1) / 2 ^ ℓ.val) ∧
    (∀ Q ∈ chain (Fin.last M), Q.size = 1) ∧
    (∀ proc : FoldedPopProcess P,
      bLeaf P proc chain = ∅ ∧
      b3 P proc chain = ∅ ∧
      Disjoint (b1 P proc chain) (b2 P proc chain) ∧
      proc.rInt = b1 P proc chain ∪ b2 P proc chain ∧
      proc.J = (b1 P proc chain).card + (b2 P proc chain).card) := by
  sorry


/-! ## 8. Appendix A: Elementary Ackermann and Löb–Wainer Hierarchy Properties -/

/-- **Lemma A.1** (`lem:ack-basic`, Ackermann and Star-Iterate Estimates):
All subclaims of Parts (1), (2), and (3) on `A_i`, `α_0`, `F_r`, `α_r`, and `α_ω`,
including `A_k(1) ≥ 2^{2^k}` for all `k ≥ 4`. -/
theorem lem_A_1_ack_basic :
    -- Part (1)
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
    -- Part (2)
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
    -- Part (3)
    ((∀ n : ℕ, 1 ≤ n → alpha0 (n + 2) ≤ alpha0 n + 1) ∧
     (∀ m u : ℕ, 1 ≤ m → 1 ≤ u →
       ((fun x : ℕ => alpha0 x + 1)^[m] u) ≤ (alpha0^[m] u) + 2) ∧
     (∀ u : ℕ, 5 ≤ u → alpha0 (2 ^ 20 * u ^ 6) ≤ alpha0 u + 1)) := by
  sorry

/-- **Proposition A.2** (`prop:lob-wainer`, Position in the Löb–Wainer Fast-Growing Hierarchy):
Two-sided comparisons between `α_0, α_r, α_ω` and `f_ω⁻¹, f_{ω+r}⁻¹, f_{ω·2}⁻¹`. -/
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


/-! ## 9. Appendix C: Left-Depth Potentials for Bounded-Gap Right Cascades -/

/-- **Lemma C.1** (`lem:cascade-potentials`, Left-Depth Potentials for Cascades):
(1) `Φ_ld(T) ≤ C(|V(T)|, 2)` drops by at least `1` per single right rotation and by at least `k`
per simultaneous right `k`-cascade;
(2) For `D = Δ + 2`, `Ψ_C(B) ≤ (D + 1)|C|` is non-increasing under right rotations, and any
block-crossing `Δ`-gapped right `k`-cascade (`k ≥ 2`) with at least one intra-block edge drops
`∑_q Ψ_{C_q}(B)` by at least `1`. -/
theorem lem_C_1_cascade_potentials :
    -- Part (1)
    (∀ {α : Type} [LinearOrder α] (T : BinaryTree α), T.IsBST →
      phiLeftDepth T ≤ Nat.choose T.num_nodes 2 ∧
      (∀ x y : α, x < y → IsRightRotEdge T x y →
        phiLeftDepth (rotateRightEdge T x y) + 1 ≤ phiLeftDepth T) ∧
      (∀ (Δ' k : ℕ) (pairs : List (α × α)), IsGappedRightCascade T Δ' k pairs →
        phiLeftDepth (execRightCascadeBatch T pairs) + k ≤ phiLeftDepth T)) ∧
    -- Part (2)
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

end
