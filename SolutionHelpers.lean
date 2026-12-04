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
public import Solution.V3Bridge

/-!
# Helper Theorems Solution (`SolutionHelpers` — `main_v3.tex`)

Proves all **34** intermediate Propositions, Lemmas, Facts, Observations, Warm-Up bounds,
and reduction Theorems specified in `ChallengeHelpers.lean` across Sections 1–7 and
Appendices A & C of `main_v3.tex`, without importing `ChallengeMain`, `ChallengeHelpers`,
or `ChallengeStandalone`.
-/

section Wiring

-- Layer 0: Leaf Modules (`Ackermann`, `BSTProjections`, `TamariPreorder`, `FoldedLaws`)
private abbrev w_lem_A_1 := Solution.Ackermann.lem_A_1_ack_basic
private abbrev w_prop_A_2 := Solution.Ackermann.prop_A_2_lob_wainer
private abbrev w_fact_3_3 := @Solution.BSTProjections.lem_3_1_bst_projection
private abbrev w_lem_3_4 := @Solution.BSTProjections.lem_3_2_cascade_equiv
private abbrev w_prop_4_2 := Solution.TamariPreorder.prop_4_1_right_reach
private abbrev w_lem_4_3 := Solution.TamariPreorder.lem_4_2_preorder_global
private abbrev w_lem_3_8 := Solution.FoldedLaws.lem_3_6_folded_laws

-- Layer 1: `Contraction`, `ScaleWeights`, `Cascades`, `KeyAssignmentSpine`
private abbrev w_lem_6_3 := Solution.Contraction.lem_6_1_build_scale_tree_of_deps w_lem_A_1
private abbrev w_lem_5_4_base := Solution.ScaleWeights.lem_5_1_tree_weights
private abbrev w_obs_7_1 := Solution.ScaleWeights.prop_7_1_dyadic_collapse
private abbrev w_lem_C_1 := Solution.Cascades.lem_4_3_cascade_potentials
private abbrev w_thm_4_1 := Solution.Cascades.thm_2_3_mod2_cascade
private abbrev w_lem_3_5 := @Solution.KeyAssignmentSpine.lem_3_3_nested_keys
private abbrev w_lem_3_6 {α : Type} [LinearOrder α] :=
  Solution.KeyAssignmentSpine.lem_3_4_spine_accounting (@w_fact_3_3) (@w_lem_3_4) (α := α)

-- Layer 2: `EmptyingMod1`, `BucketLeafB1`, `BucketB3PostEscape`
private abbrev w_lem_3_7 := Solution.EmptyingMod1.lem_3_5_emptying_sim (@w_lem_3_4)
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

-- Layer 3: `BucketB3GapsExit`
private abbrev w_lem_5_12_base :=
  Solution.BucketB3GapsExit.lem_5_8_b3_gaps
    (@w_fact_3_3) (@w_lem_3_8) (@w_lem_5_6) (@w_lem_5_7_base) (@w_lem_5_8) (@w_lem_5_11)
private abbrev w_lem_5_13_base :=
  Solution.BucketB3GapsExit.lem_5_9_bucket_b3_exit
    (@w_lem_A_1) (@w_fact_3_3) (@w_lem_3_8) (@w_prop_4_2) (@w_lem_5_4_base) (@w_lem_5_6)
    (@w_lem_5_7_base) (@w_lem_5_8) (@w_lem_5_9) (@w_lem_5_10_base) (@w_lem_5_11)

-- Layer 4: `BucketB2Pass`
private abbrev w_lem_5_14_base :=
  Solution.BucketB2Pass.lem_5_10_bucket_b2
    (@w_lem_3_8) (@w_lem_5_4_base) (@w_lem_5_7_base) (@w_lem_5_13_base)
private abbrev w_thm_5_2 :=
  Solution.BucketB2Pass.thm_2_5_mod3_pass
    (@w_lem_3_8) (@w_thm_4_1) (@w_lem_5_4_base) (@w_lem_5_6) (@w_lem_5_7_base) (@w_lem_5_13_base)

end Wiring

public section

open SplayTree


/-! ## 1. Section 1: Growth Rate and Convention Invariance of `α_ω` -/

/-- **Proposition 1.2** (`prop:omega-properties`, Growth Rate and Convention Invariance). -/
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


/-! ## 2. Section 2: Warm-Up — How Weighted Resets Beat `α` and `α*` -/

/-- **Section 2 Warm-Up (First Victory, Pettie's `α*` without Davenport–Schinzel).** -/
theorem warmup_pettie_alpha_star :
    ∃ C_pass : ℝ, 0 < C_pass ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
        (proc.J : ℝ) ≤
          C_pass * ((alphaHierarchy 1 P : ℝ) + 1) * (P : ℝ) + 7 * (P : ℝ) :=
  Solution.V3Bridge.warmup_pettie_alpha_star

/-- **Section 2 Warm-Up (Second Victory, Flat Multi-Scale Loop `α**`).** -/
theorem warmup_height1_flat_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ proc : FoldedPopProcess P,
        (proc.J : ℝ) ≤ C * (P : ℝ) * (alphaHierarchy 2 P : ℝ) :=
  Solution.V3Bridge.warmup_height1_flat_bound

/-- **Section 2 Warm-Up (Figure `fig:reset-trace`, Exact Weight Reset at Height `r = 2`).** -/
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


/-! ## 3. Section 3: Global Reduction to the Folded `POP` Process -/

/-- **Theorem 3.2** (`thm:mod1-reduction`, Reduction to the Folded `POP` Process, `C_red = 11`). -/
theorem thm_3_2_mod1_reduction :
    ∀ {α : Type} [LinearOrder α] (n m : ℕ) (init : BST α) (ops : Fin m → DequeOp α),
      init.tree.num_nodes = n →
      ValidDequeSeq init.tree ops →
      ∃ (HL : FoldedPopProcess (popCount ops)) (HR : FoldedPopProcess (ejectCount ops)),
        dequeSequenceCost init.tree ops ≤
          2 * (HL.J : ℝ) + 2 * (HR.J : ℝ) + 11 * ((n : ℝ) + (m : ℝ)) :=
  Solution.V3Bridge.thm_3_2_mod1_reduction_11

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

/-- **Lemma 3.7** (`lem:emptying-sim`, Emptying One-Sided Simulation & Spine-Folding Bijection). -/
theorem lem_3_7_emptying_sim :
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
      ∃ HL : OneSidedPopExec (popCount ops),
        HL.cPop = asn.cPopU ∧ HL.kL ≤ 2 * popCount ops - 2 ∧ HL.kL < 2 * popCount ops) ∧
    ((∀ H : BinaryTree ℕ, H.IsBST →
        (spineFoldTree H).1.IsBST ∧
        keyFinset (spineFoldTree H).1 = keyFinset H ∧
        spineUnfoldTree (spineFoldTree H).1 (spineFoldTree H).2 = H) ∧
     (∀ (P : ℕ), 1 ≤ P → ∀ exec : OneSidedPopExec P,
        exec.kL ≤ 2 * P - 2 ∧
        ∃ proc : FoldedPopProcess P,
          proc.steps = spineFoldOpList .nil exec.steps ∧
          (∀ τ : ℕ, τ ≤ exec.steps.length → proc.stateAt τ = spineFoldTree (exec.treeAt τ)) ∧
          exec.cPop ≤ P + proc.J)) :=
  w_lem_3_7

/-- **Lemma 3.8** (`lem:folded-laws`, Three Structural Laws of a Folded `POP` Process `(H̃, O_τ)`). -/
theorem lem_3_8_folded_laws (P : ℕ) (hP : 1 ≤ P) (proc : FoldedPopProcess P) :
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
         e.y < (eR e).y ∧ (eR e).y < (eR e).z) :=
  w_lem_3_8 P hP proc


/-! ## 4. Section 4: Bounded-Gap Right Cascades -/

/-- **Theorem 4.1** (`thm:mod2-cascade`, Bounded-Gap Right-Cascade Bound). -/
theorem thm_4_1_mod2_cascade :
    ∃ C_casc : ℝ, IsCascadeBoundConst C_casc :=
  w_thm_4_1

/-- **Proposition 4.2** (`prop:right-reach`, Tamari Right-Reach Characterization). -/
theorem prop_4_2_right_reach (n : ℕ) (hn : 1 ≤ n) (t₁ t₂ : BinaryTree ℕ)
    (ht₁ : t₁.IsBST) (ht₂ : t₂.IsBST)
    (hk₁ : keyFinset t₁ = Finset.Icc 1 n) (hk₂ : keyFinset t₂ = Finset.Icc 1 n) :
    RightRotReachable t₁ t₂ ↔ ∀ v ∈ Finset.Icc 1 n, rightReach t₁ v ≤ rightReach t₂ v :=
  w_prop_4_2 n hn t₁ t₂ ht₁ ht₂ hk₁ hk₂

/-- **Lemma 4.3** (`lem:preorder-global`, Preorder-`D` Summary BST Simulation). -/
theorem lem_4_3_preorder_global (N D : ℕ) (hN : 1 ≤ N) (hD : 1 ≤ D)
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
  w_lem_4_3 N D hN hD B hB hkB blocks hPart


/-! ## 5. Section 5: The Multi-Scale Contraction Pass -/

/-- **Theorem 5.2** (`thm:mod3-pass`, Scale-Tree Contraction Pass and Bisection Bound). -/
theorem thm_5_2_mod3_pass :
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
        proc.J ≤ P * (Nat.clog 2 P - 1) :=
  w_thm_5_2

/-- **Observation 5.3** (`obs:scale-floor`, Minimum Scale Floors). -/
theorem obs_5_3_scale_floor (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ M →
      5 ≤ scaleI T P ℓ ∧
      4 ≤ leafWeight T ℓ ∧
      25 * leafWeight T ℓ ≤ scaleS T P ℓ ∧
      100 ≤ scaleS T P ℓ ∧
      2 * scaleS T P ℓ ≤ scaleS T P (ℓ - 1) ∧
      200 ≤ scaleS T P (ℓ - 1) :=
  Solution.V3Bridge.obs_5_3_scale_floor P r M T hValid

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

/-- **Fact 5.5** (`fact:ultrametric`, Ultrametric Identity). -/
theorem fact_5_5_ultrametric {M : ℕ} (P : ℕ)
    (chain : Fin (M + 1) → List IntervalBlock)
    (hChain : IsNestedPartitionChain P chain)
    (a b c : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ P) :
    partSepScale P chain a c =
      min (partSepScale P chain a b) (partSepScale P chain b c) :=
  Solution.V3Bridge.fact_5_5_ultrametric P chain hChain a b c ha hab hbc hc

/-- **Lemma 5.6** (`lem:bucket-leaf`, Intra-Leaf Projection `ℛ_leaf`). -/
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
        2 * P + (leaves.attach.map (fun ⟨Q, hQ⟩ => (subProcs Q hQ).J)).sum :=
  w_lem_5_6 P hP hM proc chain hChain

/-- **Lemma 5.7** (`lem:bucket-b1`, Climbing Rotations `ℛ_↑` and Height-Free External Entries). -/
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
    (b1 P proc chain).card ≤ r * (s1.card + lpre.card) ∧
    ((b1 P proc chain).card : ℝ) < (51 : ℝ) / 25 * (r : ℝ) * (P : ℝ) ∧
    (b1 P proc chain).card < 3 * r * P ∧
    ee.card ≤ s1.card + lpre.card ∧
    (ee.card : ℝ) < (51 : ℝ) / 25 * (P : ℝ) ∧
    ee.card < 3 * P := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hValid.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := w_lem_5_7_base P r M T hValid proc
  have hs1_2P : (s1Set P T proc (scaleTreePartitionChain T P M)).card < 2 * P := by
    have : ((s1Set P T proc (scaleTreePartitionChain T P M)).card : ℝ) < 2 * (P : ℝ) := by
      linarith
    exact_mod_cast this
  have hee_3P : (eEnter P T proc (scaleTreePartitionChain T P M)).card < 3 * P := by
    have : ((eEnter P T proc (scaleTreePartitionChain T P M)).card : ℝ) < 3 * (P : ℝ) := by
      linarith
    exact_mod_cast this
  exact ⟨h1, h2, h3, hs1_2P, h4, h5, h6, h7, h8, hee_3P⟩

/-- **Lemma 5.8** (`lem:bucket-b3-intra`, Same-Scale Intra-Block Bound `ℛ_=^{in}`). -/
theorem lem_5_8_bucket_eq_intra (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    (b3Intra P proc chain).card ≤ 2 * P + proc.kRot + (eEnter P T proc chain).card ∧
    ((b3Intra P proc chain).card : ℝ) < (151 : ℝ) / 25 * (P : ℝ) ∧
    (b3Intra P proc chain).card < 7 * P :=
  w_lem_5_8 P r M T hValid proc

/-- **Lemma 5.9** (`lem:b3-post`, Step 1: Post-Depletion Exits `ℛ_=^{post}`). -/
theorem lem_5_9_eq_post (P r M : ℕ) (T : ScaleTree)
    (hValid : ValidScaleTree P r M T) (proc : FoldedPopProcess P) :
    let chain := scaleTreePartitionChain T P M
    (b3ExitPost P proc chain).card ≤ proc.kL ∧ proc.kL < 2 * P :=
  w_lem_5_9 P r M T hValid proc

/-- **Lemma 5.10** (`lem:b3-escape`, Step 2: Unique Scale per Key and Secondary-Exit Reduction). -/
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
  obtain ⟨A_esc, hsub, h18, hle⟩ := w_lem_5_10_base P r M T hValid proc
  exact ⟨A_esc, hsub, h18, lt_of_lt_of_le h18 (Nat.mul_le_mul_right P (by omega)), hle⟩

/-- **Lemma 5.11** (`lem:b3-quotient`, Step 3: Cartesian Extension and Block-Root Summary BST). -/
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
      (∀ e ∈ vXp P proc chain ℓ_val X p,
        let b := subblockIndex1 subs e.x
        let q := subblockIndex1 subs e.y
        let Gs := phaseSummaryBST P proc chain ℓ_val X p e.stepIdx
        let GsNext := phaseSummaryBST P proc chain ℓ_val X p (e.stepIdx + 1)
        p + 1 ≤ b ∧ b < q ∧ q ≤ K_X ∧
        b ∈ leftSpine Gs ∧ q ∈ leftSpine Gs ∧
        IsRightRotEdge Gs b q ∧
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
          topEmbedPhase p (traj.foldl RightCascadeTrajStep.step G))) :=
  w_lem_5_11 P r M T hValid proc ℓ X hX

/-- **Lemma 5.12** (`lem:b3-gaps`, Step 4: Spine Runs and Gap-Witness Sets). -/
theorem lem_5_12_eq_gaps (P r M : ℕ) (T : ScaleTree)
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
  obtain ⟨hp1, U_witness, hU, hle, h20⟩ := w_lem_5_12_base P r M T hValid proc
  exact ⟨hp1, U_witness, hU, hle, h20,
    lt_of_lt_of_le h20 (Nat.mul_le_mul_right P (by omega))⟩

/-- **Lemma 5.13** (`lem:bucket-b3-exit`, Height-Independent Bound on Same-Scale Rotations `ℛ_=`). -/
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
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hValid.1
  obtain ⟨hsum, h341, h348⟩ := w_lem_5_13_base C_casc hCcasc P r M T hValid proc
  refine ⟨hsum, h341, h348, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · intro hC18; nlinarith

/-- **Lemma 5.14** (`lem:bucket-b2`, Descending Rotations `ℛ_↓`). -/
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
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hValid.1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hValid.2.1.1
  have hrP : (0 : ℝ) < (r : ℝ) * (P : ℝ) := mul_pos hrpos hPpos
  obtain ⟨h1, h2, h3, h4, h5⟩ := w_lem_5_14_base C_casc hCcasc P r M T hValid proc
  have hs2_2P : (s2Set P T proc (scaleTreePartitionChain T P M)).card < 2 * P := by
    have : ((s2Set P T proc (scaleTreePartitionChain T P M)).card : ℝ) < 2 * (P : ℝ) := by
      linarith
    exact_mod_cast this
  refine ⟨h1, h2, h3, hs2_2P, h4, h5, ?_, ?_⟩
  · nlinarith
  · intro hC18; nlinarith


/-! ## 6. Section 6: Building Height-`r` Scale Trees (`BuildScaleTree`) -/

/-- **Theorem 6.1** (`thm:mod4-contraction`, Scale-Tree Contraction Bound, explicit `C₀ = 6`). -/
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
            Q.size < (max (alphaHierarchy 1 P) (2 ^ 36)) ^ 6) :=
  Solution.V3Bridge.thm_6_1_mod4_contraction_v3

/-- **Observation 6.2** (`obs:build-valid`, Termination and Validity of `BuildScaleTree`). -/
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
        16 ≤ scaleS T P ℓ ∧ 2 * scaleS T P ℓ ≤ scaleS T P (ℓ - 1)) :=
  Solution.V3Bridge.obs_6_2_build_valid r P hr hP

/-- **Lemma 6.3** (`lem:build-scale-tree`, Empty-Return and Degree-`6` Contraction). -/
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


/-! ## 7. Section 7: Concluding Remarks and the Dyadic Frontier -/

/-- **Observation 7.1** (`prop:dyadic-collapse`, Dyadic Collapse). -/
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
      proc.J = (b1 P proc chain).card + (b2 P proc chain).card) :=
  w_obs_7_1 P hP


/-! ## 8. Appendix A: Elementary Ackermann and Löb–Wainer Hierarchy Properties -/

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


/-! ## 9. Appendix C: Left-Depth Potentials for Bounded-Gap Right Cascades -/

/-- **Lemma C.1** (`lem:cascade-potentials`, Left-Depth Potentials for Cascades). -/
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

end
