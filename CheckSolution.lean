module

import SolutionMain
import SolutionHelpers
import Lean.Util.CollectAxioms

/-! Audit the dependency closure and kernel axioms of all 45 theorems across
`SolutionMain` (3 main theorems) and `SolutionHelpers` (42 helper theorems aligned to
`main_v4.tex`), independently of `ChallengeMain`, `ChallengeHelpers`, and
`ChallengeStandalone`. -/

open Lean Elab Command in
run_elab do
  let imported := (← getEnv).allImportedModuleNames
  for bad in #[`ChallengeMain, `ChallengeHelpers, `ChallengeStandalone, `Challenge] do
    if imported.contains bad then
      throwError "Solution transitively imports blueprint module {bad}!"
  let forbidden : Array Name := #[
    `Solution.LegacyDefinitions,
    `Solution.LegacyProof,
    `Solution.Bridge
  ]
  let legacyImports := imported.filter fun name => forbidden.any (·.isPrefixOf name)
  unless legacyImports.isEmpty do
    throwError "Solution imports forbidden legacy proof/conversion modules: {legacyImports}"
  logInfo "Neither SolutionMain nor SolutionHelpers imports ChallengeMain/ChallengeHelpers/ChallengeStandalone or legacy modules."

  let targets : Array Name := #[
    -- ChallengeMain (3)
    ``thm_1_3_main,
    ``thm_1_3_main_total,
    ``deque_ordinal_omega_ackermann_bound,
    -- §1 (1)
    ``prop_1_2_omega_properties,
    -- §2 Warm-Up (4)
    ``lem_2_1_one_scale,
    ``prop_2_2_alpha_star,
    ``warmup_height1_flat_bound,
    ``warmup_reset_trace_r2,
    -- §3 Reduction (8)
    ``eq_3_K_budget,
    ``thm_3_2_mod1_reduction,
    ``fact_3_3_bst_projection,
    ``lem_3_4_cascade_equiv,
    ``lem_3_5_nested_keys,
    ``lem_3_6_spine_accounting,
    ``lem_3_7_emptying_sim,
    ``lem_3_8_folded_laws,
    -- §4 Bounded-Gap Cascades (4)
    ``thm_4_1_mod2_cascade,
    ``thm_4_1_mod2_cascade_18,
    ``prop_4_2_right_reach,
    ``lem_4_3_preorder_global_eq,
    -- §5 Scale-Tree Contraction Pass (14)
    ``thm_5_2_mod3_pass,
    ``obs_5_3_scale_floor,
    ``lem_5_4_tree_weights,
    ``fact_5_5_ultrametric,
    ``v4_rotation_partition,
    ``lem_5_6_bucket_leaf,
    ``lem_5_7_bucket_climbing,
    ``lem_5_8_bucket_eq_intra,
    ``lem_5_9_eq_post,
    ``lem_5_10_eq_escape,
    ``lem_5_11_b3_quotient,
    ``lem_5_12_b3_gaps,
    ``lem_5_13_bucket_same_scale,
    ``lem_5_14_bucket_descending,
    -- §6 BuildScaleTree & Final Assembly (4)
    ``thm_6_1_mod4_contraction,
    ``obs_6_2_build_valid,
    ``lem_6_3_build_scale_tree,
    ``eq_6_J_final,
    -- §7 Dyadic Frontier (1)
    ``obs_7_1_dyadic_collapse,
    -- App. A (2)
    ``lem_A_1_ack_basic,
    ``prop_A_2_lob_wainer,
    -- App. B (1)
    ``lem_B_1_fold_steps,
    -- App. C (2)
    ``lem_C_1_cascade_potentials,
    ``lem_C_2_summary_general,
    -- App. D (1)
    ``lem_D_1_prev_rotation
  ]
  unless targets.size == 45 do
    throwError "Expected 45 target theorems, got {targets.size}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in targets do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom in {name}: {axiomName}"
    logInfo m!"{name} uses only standard Lean axioms: {axioms}"
  logInfo m!"All {targets.size} theorems verified with standard Lean axioms only."
