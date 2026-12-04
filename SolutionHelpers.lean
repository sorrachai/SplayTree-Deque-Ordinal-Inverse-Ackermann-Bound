module

public import Challenge.V4Definitions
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
public import Solution.V3Bridge
public import Solution.V4OneSided
public import Solution.V4Cascades
public import Solution.V4Pass
public import Solution.V4MainAndTree

/-!
# Helper Theorems Solution (`SolutionHelpers` — `main_v4.tex`)

Proves all **42** intermediate Propositions, Lemmas, Facts, Observations, key Equations,
Warm-Up bounds, and reduction Theorems specified in `ChallengeHelpers.lean` across
Sections 1–7 and Appendices A–D of `main_v4.tex`, without importing `ChallengeMain`,
`ChallengeHelpers`, or `ChallengeStandalone`.
-/

section Wiring

open SplayTree
open Solution.V4OneSided

private abbrev w_lem_A_1 := Solution.Ackermann.lem_A_1_ack_basic
private abbrev w_prop_A_2 := Solution.Ackermann.prop_A_2_lob_wainer
private abbrev w_fact_3_3 := @Solution.BSTProjections.lem_3_1_bst_projection
private abbrev w_lem_3_4 := @Solution.BSTProjections.lem_3_2_cascade_equiv
private abbrev w_prop_4_2_nat := Solution.TamariPreorder.prop_4_1_right_reach
private abbrev w_lem_C_2 := Solution.TamariPreorder.lem_4_2_preorder_global
private abbrev w_lem_3_8 := Solution.FoldedLaws.lem_3_6_folded_laws
private abbrev w_lem_6_3 := Solution.Contraction.lem_6_1_build_scale_tree_of_deps w_lem_A_1
private abbrev w_lem_5_4_base := Solution.ScaleWeights.lem_5_1_tree_weights
private abbrev w_obs_7_1 := Solution.ScaleWeights.prop_7_1_dyadic_collapse
private abbrev w_lem_C_1 := Solution.Cascades.lem_4_3_cascade_potentials
private abbrev w_lem_3_5 := @Solution.KeyAssignmentSpine.lem_3_3_nested_keys
private abbrev w_lem_3_6 {α : Type} [LinearOrder α] :=
  Solution.KeyAssignmentSpine.lem_3_4_spine_accounting (@w_fact_3_3) (@w_lem_3_4) (α := α)
private abbrev w_lem_3_7 := Solution.EmptyingMod1.lem_3_5_emptying_sim (@w_lem_3_4)
private abbrev w_lem_5_8 :=
  Solution.BucketLeafB1.lem_5_4_bucket_b3_intra (@w_lem_3_8) (@w_lem_5_4_base)
private abbrev w_lem_5_9 := Solution.BucketB3PostEscape.lem_5_5_b3_post
private abbrev w_lem_5_10_base :=
  Solution.BucketB3PostEscape.lem_5_6_b3_escape (@w_lem_3_8) (@w_lem_5_4_base)

private theorem w_pass_1030_full :
    (0 : ℝ) < 1030 ∧
    ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
      (∀ (r M : ℕ) (T : ScaleTree), ValidScaleTree P r M T →
        let leaves := scaleTreePartitionChain T P M (Fin.last M)
        (∀ Q ∈ leaves, 1 ≤ Q.size ∧ Q.size < 2 * scaleS T P M) ∧
        (leaves.map IntervalBlock.size).sum = P ∧
        ∃ subProcs : (Q : IntervalBlock) → Q ∈ leaves → FoldedPopProcess Q.size,
          (proc.J : ℝ) ≤
            (1030 : ℝ) * (r : ℝ) * (P : ℝ) +
              ((leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum : ℝ)) ∧
      proc.J ≤ P * (Nat.clog 2 P - 1) := by
  have h := Solution.V4Pass.thm_5_2_mod3_pass_of_casc 18
    Solution.V4Cascades.thm_4_1_mod2_cascade_18
  rwa [show (18 : ℝ) * 18 + 706 = 1030 by norm_num] at h

private theorem w_pass_1030 : Solution.V4MainAndTree.IsPassBoundConst 1030 :=
  ⟨w_pass_1030_full.1, fun P hP proc => (w_pass_1030_full.2 P hP proc).1⟩

private theorem w_bisection :
    ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
      proc.J ≤ P * (Nat.clog 2 P - 1) :=
  fun P hP proc => (w_pass_1030_full.2 P hP proc).2

private theorem ofFolded_J {P : ℕ} (fp : FoldedPopProcess P) :
    (ofFoldedPopProcess fp).J = fp.J := rfl

private theorem card_climbingTerminal_eq {M P : ℕ} (T : ScaleTree) (fp : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) :
    (climbingTerminal P T fp chain).card =
      (s1Set P T fp chain).card + (bLeafPre P fp chain).card := by
  unfold climbingTerminal
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro e he1 he2
  have hb1 : e ∈ b1 P fp chain := (Finset.mem_filter.mp he1).1
  have hle : partSepScale P chain e.x e.y ≤ M := (Finset.mem_filter.mp hb1).2.2.2
  have heq : partSepScale P chain e.x e.y = M + 1 := (Finset.mem_filter.mp he2).2.1
  omega

end Wiring

public section

open SplayTree
open Solution.V4OneSided


/-! ## 1. Section 1: Growth Rate and Convention Invariance of `α_ω` -/

/-- **Fact 1.2** (`prop:omega-properties`, Growth Rate and Convention Invariance). -/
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
      alphaOmegaDiag n ≤ alphaOmega n + 1 ∧ alphaOmega n ≤ alphaOmegaDiag n + 2) :=
  Solution.V3Bridge.prop_1_2_omega_properties


/-! ## 2. Section 2: Warm-Up — One Scale, `α*`, and Flat Lists -/

/-- **Lemma 2.1** (`lem:one-scale`, A Pass with One Scale). -/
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
  refine ⟨1030, by norm_num, fun P hP proc hfit => ?_⟩
  obtain ⟨hPart, hsz, hpre, hsum, subProcs, hJ⟩ :=
    Solution.V4MainAndTree.lem_2_1_one_scale_of_pass w_pass_1030 P hP
      (toFoldedPopProcess proc) hfit
  refine ⟨hPart, hsz, hpre, hsum, fun Q hQ => ofFoldedPopProcess (subProcs Q hQ), ?_⟩
  rw [toFolded_J]
  exact hJ

/-- **Proposition 2.2** (`prop:alpha-star`, One Scale per Pass — Pettie's `α*` Bound). -/
theorem prop_2_2_alpha_star :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : OneSidedProcess P,
        2 * proc.J < P * P ∧
        (proc.J : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 7 * (P : ℝ) ∧
        (proc.J : ℝ) ≤ c₀ * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 100 * (P : ℝ) := by
  refine ⟨1030, by norm_num, fun P hP proc => ?_⟩
  let fp := toFoldedPopProcess proc
  have htriv := Solution.V4MainAndTree.folded_J_lt_sq_div_two P hP fp
  have hstar := Solution.V4MainAndTree.prop_2_2_alpha_star_of_pass w_pass_1030 w_bisection P hP fp
  rw [← toFolded_J proc] at htriv hstar
  exact ⟨htriv, hstar.1, hstar.2⟩

/-- **Section 2 Remark (`main_v4.tex`, Flat Multi-Scale Loop `α**`).** -/
theorem warmup_height1_flat_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : OneSidedProcess P,
        (proc.J : ℝ) ≤ C * (P : ℝ) * (alphaHierarchy 2 P : ℝ) := by
  obtain ⟨C, hC, h⟩ := Solution.V3Bridge.warmup_height1_flat_bound
  refine ⟨C, hC, fun P hP proc => ?_⟩
  simpa [toFolded_J] using h P hP (toFoldedPopProcess proc)

/-- **Section 2 Arithmetic Sanity Check (Exact Weight Reset at Height `r = 2`).** -/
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
  Solution.V3Bridge.warmup_reset_trace_r2


/-! ## 3. Section 3: One-Sided Processes and Global Reduction -/

/-- **Definition 3.1 Invariants & Equation `(3.1)`** (`def:folded-pop`, `eq:K-budget`). -/
theorem eq_3_K_budget (P : ℕ) (proc : OneSidedProcess P) :
    (∀ τ : ℕ, τ ≤ proc.steps.length →
      (proc.treeAt τ).IsBST ∧
      keyFinset (proc.treeAt τ) ⊆ Finset.Icc 1 P ∧
      (proc.treeAt τ = .nil ↔ proc.b1At τ = none) ∧
      (∀ b, proc.b1At τ = some b → b ∈ leftSpine (proc.treeAt τ)) ∧
      rootHasNoRightChild (proc.treeAt τ)) ∧
    (P = 0 → proc.steps = []) ∧
    (1 ≤ P → proc.kappa ≤ 2 * P - 2 ∧ proc.kappa < 2 * P) :=
  Solution.V4OneSided.eq_3_K_budget P proc

/-- **Theorem 3.2** (`thm:mod1-reduction`, Reduction to One-Sided Processes, `C_red = 11`). -/
theorem thm_3_2_mod1_reduction :
    ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes = n →
      ValidDequeSeq init.tree ops →
      ∃ (HL : OneSidedProcess (popCount ops)) (HR : OneSidedProcess (ejectCount ops)),
        dequeSequenceCost init.tree ops ≤
          2 * (HL.J : ℝ) + 2 * (HR.J : ℝ) + 11 * ((n : ℝ) + (m : ℝ)) := by
  intro α _ n m init ops hn hval
  obtain ⟨HL, HR, hcost⟩ := Solution.V3Bridge.thm_3_2_mod1_reduction_11 n m init ops hn hval
  exact ⟨ofFoldedPopProcess HL, ofFoldedPopProcess HR, hcost⟩

/-- **Fact 3.3** (`lem:projection-stub`, BST Projection Under Rotations and Splicing). -/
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
           (xMax ∉ S → restrictTree tMax S = restrictTree t S))) :=
  w_fact_3_3 t S ht hLCA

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
       SplayTree.eject t = ejectCascade t) :=
  w_lem_3_4 t ht hne

/-- **Lemma 3.5** (`lem:nested-keys`, Offline Three-Way Key Assignment). -/
theorem lem_3_5_nested_keys {α : Type} [LinearOrder α] {m : ℕ}
    (init : BST α) (ops : Fin m → DequeOp α) (hValid : ValidDequeSeq init.tree ops) :
    ∃ asn : ThreeWayKeyAssignment init ops,
      asn.VL.card = popCount ops ∧
      asn.VM.card + 2 * (popCount ops + ejectCount ops) = init.tree.num_nodes + m ∧
      asn.VR.card = ejectCount ops ∧
      asn.everPresentKeys = asn.VL ∪ asn.VM ∪ asn.VR ∧
      (∀ x ∈ asn.VL, ∀ y ∈ asn.VM, x < y) ∧
      (∀ y ∈ asn.VM, ∀ z ∈ asn.VR, y < z) :=
  w_lem_3_5 init ops hValid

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
      asn.W i.succ = pairs.foldl (fun acc p => rotateRightEdge acc p.1 p.2) (asn.W i.castSucc)) :=
  w_lem_3_6 n m init ops hn hValid asn

/-- **Lemma 3.7** (`lem:emptying-sim`, One-Sided Simulation). -/
theorem lem_3_7_emptying_sim :
    (∀ {α : Type} [LinearOrder α] (H_init : BinaryTree α),
      H_init.IsBST →
      ∃ initSteps : List (RevSpineOp α),
        ValidRevSpineOps .nil initSteps ∧
        initSteps.foldl RevSpineOp.step .nil = H_init ∧
        (initSteps.filter (fun | .push _ => true | _ => false)).length = H_init.num_nodes ∧
        (initSteps.filter (fun | .rotLeftRoot => true | _ => false)).length =
          H_init.num_nodes - (rightSpine H_init).length) ∧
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
    (∀ {α : Type} [LinearOrder α] {m : ℕ} (init : BST α) (ops : Fin m → DequeOp α)
       (asn : ThreeWayKeyAssignment init ops),
      ValidDequeSeq init.tree ops → 1 ≤ popCount ops →
      (∃ HL : OneSidedPopExec (popCount ops),
        HL.cPop = asn.cPopU ∧ HL.kL ≤ 2 * popCount ops - 2 ∧ HL.kL < 2 * popCount ops) ∧
      (∃ proc : OneSidedProcess (popCount ops),
        asn.cPopU ≤ popCount ops + proc.J)) := by
  refine ⟨fun {_} _ H hBST => Solution.V4OneSided.lem_3_7_rev_spine_general H hBST,
    w_lem_3_7.1, fun {α} _ {m} init ops asn hval hpos => ?_⟩
  obtain ⟨HL, hcPop, hkL1, hkL2⟩ := w_lem_3_7.2.1 init ops asn hval hpos
  obtain ⟨proc, _, _, _, hJ⟩ :=
    Solution.V4OneSided.fold_oneSidedPopExec (popCount ops) hpos HL
  exact ⟨⟨HL, hcPop, hkL1, hkL2⟩, ⟨proc, hcPop ▸ hJ⟩⟩

/-- **Lemma 3.8** (`lem:folded-laws`, Anchors and Frozen Intervals). -/
theorem lem_3_8_folded_laws (P : ℕ) (hP : 1 ≤ P) (proc : OneSidedProcess P) :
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
  have ⟨h1, h2, _⟩ := w_lem_3_8 P hP (toFoldedPopProcess proc)
  have ⟨hpush, hshift⟩ := Solution.V4OneSided.lem_3_8_push_shift_anchor P hP proc
  exact ⟨⟨h1.1, hpush, hshift, h1.2.1, h1.2.2.1, h1.2.2.2⟩, h2⟩


/-! ## 4. Section 4: Bounded-Gap Right Cascades -/

/-- **Theorem 4.1** (`thm:mod2-cascade`, Cascades with Gaps — Existential Form). -/
theorem thm_4_1_mod2_cascade :
    ∃ C_casc : ℝ, IsCascadeBoundConst C_casc :=
  ⟨18, Solution.V4Cascades.thm_4_1_mod2_cascade_18⟩

/-- **Theorem 4.1 / Appendix C** (`thm:mod2-cascade`, Sharp Constant `18`). -/
theorem thm_4_1_mod2_cascade_18 :
    IsCascadeBoundConst 18 ∧
    ∀ (i Δ' N : ℕ) {α : Type} [LinearOrder α]
      (B₀ : BinaryTree α) (traj : List (RightCascadeTrajStep α)),
      1 ≤ i → 1 ≤ N → N ≤ ackermann i 1 →
      B₀.IsBST → B₀.num_nodes = N →
      ValidRightCascadeTraj Δ' (2 * i) B₀ traj →
      countCascadeBatches traj ≤ 6 * (Δ' + 3) * N :=
  ⟨Solution.V4Cascades.thm_4_1_mod2_cascade_18, Solution.V4Cascades.thm_4_1_mod2_cascade_sharp⟩

/-- **Proposition 4.2** (`prop:right-reach`, Reachability by Right Rotations). -/
theorem prop_4_2_right_reach :
    (∀ {α : Type} [LinearOrder α] (t₁ t₂ : BinaryTree α),
      t₁.IsBST → t₂.IsBST → (∀ v : α, v ∈ t₁ ↔ v ∈ t₂) →
      (RightRotReachable t₁ t₂ ↔ RightReachLe t₁ t₂)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (t₁ t₂ : BinaryTree ℕ),
      t₁.IsBST → t₂.IsBST →
      keyFinset t₁ = Finset.Icc 1 n → keyFinset t₂ = Finset.Icc 1 n →
      (RightRotReachable t₁ t₂ ↔ ∀ v ∈ Finset.Icc 1 n, rightReach t₁ v ≤ rightReach t₂ v)) :=
  ⟨fun {_} _ t₁ t₂ ht₁ ht₂ hk =>
      Solution.V4Cascades.prop_4_2_right_reach_general t₁ t₂ ht₁ ht₂ hk,
   w_prop_4_2_nat⟩

/-- **Lemma 4.3** (`lem:preorder-global`, Tree of Block Roots — Exact Equality at `D = 1`). -/
theorem lem_4_3_preorder_global_eq (N : ℕ) (hN : 1 ≤ N)
    (B : BinaryTree ℕ) (hB : B.IsBST) (hkB : keyFinset B = Finset.Icc 1 N)
    (blocks : List IntervalBlock) (hPart : IsContiguousBlockPartition N blocks) :
    (IsLCAClosed B (preorderSummarySet B blocks 1 : Set ℕ) ∧
     (preorderSummaryBST B blocks 1).IsBST ∧
     keyFinset (preorderSummaryBST B blocks 1) = preorderSummarySet B blocks 1 ∧
     (preorderSummarySet B blocks 1).card = blocks.length ∧
     (blockRootSummaryBST B blocks).IsBST ∧
     keyFinset (blockRootSummaryBST B blocks) = Finset.Icc 1 blocks.length ∧
     normalizeBST (preorderSummaryBST B blocks 1) = blockRootSummaryBST B blocks) ∧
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
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hp2⟩ :=
    Solution.V4Cascades.lem_4_3_preorder_global_eq N hN B hB hkB blocks hPart
  exact ⟨⟨h1, h2, h3, h4, h5, h6,
    Solution.V4Cascades.normalizeBST_preorderSummaryBST_one_eq_blockRootSummaryBST
      N hN B hB hkB blocks hPart⟩, hp2⟩


/-! ## 5. Section 5: A Pass Over a Scale Tree -/

/-- **Theorem 5.2** (`thm:mod3-pass`, Pass Theorem & Bisection Bound, `C_pass = 1030`). -/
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
  refine ⟨1030, by norm_num, fun P hP proc => ?_⟩
  obtain ⟨hpass, hbis⟩ := w_pass_1030_full.2 P hP (toFoldedPopProcess proc)
  refine ⟨fun r M T hValid => ?_, hbis⟩
  obtain ⟨hsz, hsum, subProcs, hJ⟩ := hpass r M T hValid
  refine ⟨hsz, hsum, fun Q hQ => ofFoldedPopProcess (subProcs Q hQ), ?_⟩
  rw [toFolded_J]
  exact hJ

/-- **Observation 5.3** (`obs:scale-floor`, Block Sizes & Scale Floors). -/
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
        2 ≤ K_X ∧ K_X ≤ ackermann (scaleI T P ℓ) 1) :=
  Solution.V4Pass.obs_5_3_scale_floor_v4 P r M T hValid

/-- **Lemma 5.4** (`lem:tree-weights`, Height-Independent Weight Convergence). -/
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
    (sigmaScaleTree T chain : ℝ) < (P : ℝ) / 50 :=
  Solution.V3Bridge.lem_5_4_tree_weights P r M T hValid

/-- **Fact 5.5** (`fact:ultrametric`, Ultrametric Rule). -/
theorem fact_5_5_ultrametric {M : ℕ} (P : ℕ)
    (chain : Fin (M + 1) → List IntervalBlock)
    (hChain : IsNestedPartitionChain P chain)
    (a b c : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ P) :
    partSepScale P chain a c =
      min (partSepScale P chain a b) (partSepScale P chain b c) :=
  Solution.V3Bridge.fact_5_5_ultrametric P chain hChain a b c ha hab hbc hc

/-- **Section 5.2 Four-Way Rotation Partition** (`subsec:bucket-defs`). -/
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
  let fp := toFoldedPopProcess proc
  have hL := toFolded_leafRotations proc chain hChain
  have hU := toFolded_climbingRotations proc chain hChain
  have hE := toFolded_sameScaleRotations proc chain
  have hD := toFolded_descendingRotations proc chain
  have hp := Solution.V4Pass.v4_rotation_partition P hP hM fp chain hChain
  dsimp only at hp ⊢
  rw [hL, hU, hE, hD, toFolded_rInt, toFolded_J]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2, ⟨fp, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **Lemma 5.6** (`lem:bucket-leaf`, Leaf Rotations `ℛ_leaf`). -/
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
  obtain ⟨_, _, _, hsum, hpos, subProcs, _, hle⟩ :=
    Solution.V4Pass.lem_5_6_bucket_leaf_v4 P hP hM (toFoldedPopProcess proc) chain hChain
  refine ⟨hsum, hpos, fun Q hQ => ofFoldedPopProcess (subProcs Q hQ), ?_⟩
  rw [toFolded_leafRotations proc chain hChain]
  exact hle

/-- **Lemma 5.7** (`lem:bucket-b1`, Climbing Rotations `ℛ_↑` = `b1 ∪ bLeafPre`). -/
theorem lem_5_7_bucket_climbing (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
    let rUp := proc.climbingRotations chain
    let term := proc.climbingTerminal T chain
    let entries := proc.climbingEntries T chain
    term ⊆ rUp ∧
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
    (term.card ≤ 2 * P + 2 * sigmaScaleTree T chain ∧
     (term.card : ℝ) < (51 : ℝ) / 25 * (P : ℝ) ∧
     term.card ≤ 3 * P) ∧
    (rUp.card ≤ (r + 1) * term.card ∧
     (rUp.card : ℝ) < (51 : ℝ) / 25 * ((r : ℝ) + 1) * (P : ℝ) ∧
     rUp.card ≤ 3 * (r + 1) * P ∧
     entries.card ≤ term.card ∧
     (entries.card : ℝ) < (51 : ℝ) / 25 * (P : ℝ) ∧
     entries.card ≤ 3 * P) := by
  have hChain := Solution.BucketB3PostEscape.Internal57.validScaleTree_chain hValid
  have h := Solution.V4Pass.lem_5_7_bucket_climbing_v4 P r M T hValid (toFoldedPopProcess proc)
  dsimp only [rotLeftScale, rotRightScale] at h ⊢
  rw [toFolded_climbingRotations proc _ hChain,
      toFolded_climbingTerminal T proc _ hChain,
      toFolded_climbingEntries T proc _ hChain]
  exact h

/-- **Lemma 5.8** (`lem:bucket-b3-intra`, Confined Same-Scale Rotations). -/
theorem lem_5_8_bucket_eq_intra (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
    (proc.sameScaleConfined chain).card ≤
      2 * P + proc.kRot + (proc.climbingEntries T chain).card ∧
    ((proc.sameScaleConfined chain).card : ℝ) < (151 : ℝ) / 25 * (P : ℝ) ∧
    (proc.sameScaleConfined chain).card < 7 * P := by
  have hChain := Solution.BucketB3PostEscape.Internal57.validScaleTree_chain hValid
  have h := w_lem_5_8 P r M T hValid (toFoldedPopProcess proc)
  dsimp only at h ⊢
  rw [toFolded_sameScaleConfined proc _, toFolded_kRot proc,
      toFolded_climbingEntries T proc _ hChain]
  exact h

/-- **Lemma 5.9** (`lem:b3-post`, Late Exits). -/
theorem lem_5_9_eq_post (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
    (proc.sameScaleLateExit chain).card ≤ proc.kappa ∧ proc.kappa < 2 * P := by
  have h := w_lem_5_9 P r M T hValid (toFoldedPopProcess proc)
  dsimp only at h ⊢
  rw [toFolded_sameScaleLateExit proc _, toFolded_kappa proc]
  exact h

/-- **Lemma 5.10** (`lem:b3-escape`, Core Exits That Are Not Lead Exits). -/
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
  obtain ⟨A_esc, hsub, h18, hle⟩ := w_lem_5_10_base P r M T hValid (toFoldedPopProcess proc)
  refine ⟨A_esc, ?_, h18, by omega, ?_⟩
  · simpa [toFolded_sameScaleCoreExit] using hsub
  · simpa [toFolded_sameScaleCoreExit, toFolded_leadExits] using hle

/-- **Lemma 5.11** (`lem:b3-quotient`, Tree of Blocks `G_p(τ)`). -/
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
      (∀ τ ∈ Finset.Icc tStart tEnd,
        let G := proc.phaseSummaryBST chain ℓ_val X p τ
        G.IsBST ∧ keyFinset G = Finset.Icc (p + 1) K_X) ∧
      (∀ τ₁ τ₂ : ℕ, tStart ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ tEnd →
        RightRotReachable
          (proc.phaseSummaryBST chain ℓ_val X p τ₁)
          (proc.phaseSummaryBST chain ℓ_val X p τ₂)) ∧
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
    (∀ p ∈ Finset.Icc 1 (K_X - 2),
      let tBridge := proc.popStepIdx (subblock1 subs (p + 1)).lo
      proc.phaseSummaryBST chain ℓ_val X (p + 1) tBridge =
        restrictTree (proc.phaseSummaryBST chain ℓ_val X p tBridge) {c : ℕ | p + 2 ≤ c}) := by
  have h := Solution.V4Pass.lem_5_11_b3_quotient_v4 P r M T hValid (toFoldedPopProcess proc) ℓ X hX
  simpa only [toFolded_phaseSummaryBST, toFolded_phaseBlockBST, toFolded_phaseCoreExits,
    toFolded_tauEmpty, toFolded_popStepIdx, toFoldedPopProcess_steps] using h

/-- **Lemma 5.12** (`lem:b3-gaps`, Lead Blocks on the Left Spine — All Gaps, `< 15 P`). -/
theorem lem_5_12_b3_gaps (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : OneSidedProcess P) :
    let chain := scaleTreePartitionChain T P M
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
  have hChain := Solution.BucketB3PostEscape.Internal57.validScaleTree_chain hValid
  let fp := toFoldedPopProcess proc
  obtain ⟨hp1, U, hUlocal, hUle, hUlt⟩ := Solution.V4Pass.lem_5_12_b3_gaps_v4 P r M T hValid fp
  refine ⟨?_, U, ?_, ?_, hUlt⟩
  · simpa only [toFolded_phaseSummaryBST, toFolded_leadBlocks, toFolded_leadPopKey,
      toFolded_tauEmpty, toFolded_popStepIdx] using hp1
  · simpa only [toFolded_phaseSummaryBST, toFolded_leadBlocks, toFolded_popStepIdx] using hUlocal
  · rw [toFolded_sameScaleConfined proc _, toFolded_climbingTerminal T proc _ hChain,
        toFolded_kappa proc, card_climbingTerminal_eq, ← Nat.add_assoc]
    exact hUle

/-- **Lemma 5.13** (`lem:bucket-b3-exit`, Same-Scale Rotations `ℛ_=` and Lead Exits). -/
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
  have h := Solution.V4Pass.lem_5_13_bucket_same_scale_v4 C_casc hCcasc P r M T hValid
    (toFoldedPopProcess proc)
  simpa only [toFolded_sameScaleRotations, toFolded_sameScaleConfined, toFolded_sameScaleExiting,
    toFolded_sameScaleCoreExit, toFolded_sameScaleLateExit, toFolded_leadExits,
    sameScaleConfined, sameScaleExiting, sameScaleCoreExit, sameScaleLateExit,
    sameScaleLeadExit] using h

/-- **Lemma 5.14** (`lem:bucket-b2`, Descending Rotations `ℛ_↓`). -/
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
  have hChain := Solution.BucketB3PostEscape.Internal57.validScaleTree_chain hValid
  have h := Solution.V4Pass.lem_5_14_bucket_descending_v4 C_casc hCcasc P r M T hValid
    (toFoldedPopProcess proc)
  dsimp only at h ⊢
  rw [toFolded_descendingTerminal T proc _,
      toFolded_descendingRotations proc _,
      toFolded_climbingEntries T proc _ hChain,
      toFolded_sameScaleRotations proc _]
  exact h


/-! ## 6. Section 6: Building the Scale Tree and Proof of the Main Theorem -/

/-- **Theorem 6.1** (`thm:mod4-contraction`, A Tree of Exact Height `r`). -/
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
            Q.size < (max (alphaHierarchy 1 P) (2 ^ 36)) ^ 6) :=
  Solution.V4MainAndTree.thm_6_1_mod4_contraction_v4

/-- **Observation 6.2** (`obs:build-valid`, The Construction Is Valid). -/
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
        ∃ q W S_in : ℕ, BuildCallTrace r P ν q W S_in ∧ W = pathWeight ν) :=
  Solution.V4MainAndTree.obs_6_2_build_valid_v4 r P hr hP

/-- **Lemma 6.3** (`lem:build-scale-tree`, What a Call Achieves). -/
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
       scaleS T P M = S_out ∧ S_out = (buildScaleTree r 0 1 P).2) :=
  w_lem_6_3 r P hr hP

/-- **Equation `(6.1)`** (`eq:J-final`, Section 6 One-Sided Process Bound via `prop:alpha-star`). -/
theorem eq_6_J_final (P : ℕ) (hP : 1 ≤ P) (proc : OneSidedProcess P) :
    (proc.J : ℝ) ≤ (11337 : ℝ) * (P : ℝ) * (alphaOmega P : ℝ) := by
  have h := Solution.V4MainAndTree.eq_6_J_final_section6_of_pass w_pass_1030 w_bisection
    P hP (toFoldedPopProcess proc)
  rw [show (11 : ℝ) * 1030 + 7 = 11337 by norm_num, ← toFolded_J proc] at h
  exact h


/-! ## 7. Section 7: Concluding Remarks and the Dyadic Frontier -/

/-- **Proposition 7.1** (`prop:dyadic-collapse`, Dyadic Collapse). -/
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
  obtain ⟨hM, hChain, hmax, hleaf, hfp⟩ := w_obs_7_1 P hP
  refine ⟨hM, hChain, hmax, hleaf, fun proc => ?_⟩
  let fp := toFoldedPopProcess proc
  let chain := dyadicPartitionChain P
  obtain ⟨hbLeaf, hb3, hdisj, hrInt, hJ⟩ := hfp fp
  have hPre : bLeafPre P fp chain = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have : e ∈ bLeaf P fp chain := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
    rw [hbLeaf] at this; exact Finset.notMem_empty e this
  have hExit : bLeafExit P fp chain = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have : e ∈ bLeaf P fp chain := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
    rw [hbLeaf] at this; exact Finset.notMem_empty e this
  have hAct : bLeafAct P fp chain = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have : e ∈ bLeaf P fp chain := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
    rw [hbLeaf] at this; exact Finset.notMem_empty e this
  have hL : proc.leafRotations chain = ∅ := by
    rw [toFolded_leafRotations proc chain hChain, leafRotations, hExit, hAct, Finset.union_empty]
  have hU : proc.climbingRotations chain = b1 P fp chain := by
    rw [toFolded_climbingRotations proc chain hChain, climbingRotations, hPre, Finset.union_empty]
  have hE : proc.sameScaleRotations chain = ∅ := by
    rw [toFolded_sameScaleRotations proc chain, sameScaleRotations, hb3]
  have hD : proc.descendingRotations chain = b2 P fp chain := by
    rw [toFolded_descendingRotations proc chain, descendingRotations]
  exact ⟨hL, hE, hU ▸ hD ▸ hdisj, by rw [toFolded_rInt, hU, hD]; exact hrInt,
    by rw [toFolded_J, hU, hD]; exact hJ⟩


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
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hp2, hp3⟩ := w_lem_A_1
  exact ⟨⟨h1, h2, h3, h4, Solution.V3Bridge.ackermann_col1_ge_pow_pow, h5, h6, h7, h8⟩, hp2, hp3⟩

/-- **Proposition A.2** (`prop:lob-wainer`, Position in the Löb–Wainer Fast-Growing Hierarchy). -/
theorem prop_A_2_lob_wainer :
    ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      (lobWainerInv lobWainerOmega n ≤ alpha0 n ∧
        alpha0 n ≤ lobWainerInv lobWainerOmega n + 2) ∧
      (alphaHierarchy r n ≤ 3 * lobWainerInv (lobWainerOmegaPlus r) n ∧
        (alphaHierarchy r n : ℝ) / 3 ≤ (lobWainerInv (lobWainerOmegaPlus r) n : ℝ) ∧
        lobWainerInv (lobWainerOmegaPlus r) n ≤ max (alphaHierarchy r n) 2) ∧
      (lobWainerInv lobWainerOmegaTwo n ≤ alphaOmega n + 1 ∧
        alphaOmega n ≤ lobWainerInv lobWainerOmegaTwo n + 2) :=
  w_prop_A_2


/-! ## 9. Appendix B: Folding and Unfolding Bijection -/

/-- **Lemma B.1** (`lem:fold-steps`, Steps of the Folded and the Unfolded Tree). -/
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
  Solution.V4OneSided.lem_B_1_fold_steps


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
            (blocks.map (fun C => psiBlock C D B)).sum)) :=
  w_lem_C_1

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
          preorderSummaryBST B' blocks D = preorderSummaryBST B blocks D))) :=
  w_lem_C_2 N D hN hD B hB hkB blocks hPart


/-! ## 11. Appendix D: Previous Rotation of the Same Key -/

/-- **Lemma D.1** (`lem:prev-rotation`, The Previous Rotation of the Same Key). -/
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
        e.y < (eR e).y ∧ (eR e).y < (eR e).z ∧ (eR e).z ≤ e.z :=
  Solution.V4OneSided.lem_D_1_prev_rotation P hP proc

end
