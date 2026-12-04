module

import SolutionMain
import SolutionHelpers
import Lean.Util.CollectAxioms

/-! Audit the dependency closure and kernel axioms of all 36 theorems across
`SolutionMain` (2 main theorems) and `SolutionHelpers` (34 helper theorems aligned to
`main_v3.tex`), independently of `ChallengeMain`, `ChallengeHelpers`, and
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
    -- ChallengeMain (2)
    ``thm_1_3_main,
    ``deque_ordinal_omega_ackermann_bound,
    -- §1 (1)
    ``prop_1_2_omega_properties,
    -- §2 Warm-Up (3)
    ``warmup_pettie_alpha_star,
    ``warmup_height1_flat_bound,
    ``warmup_reset_trace_r2,
    -- §3 Reduction (7)
    ``thm_3_2_mod1_reduction,
    ``fact_3_3_bst_projection,
    ``lem_3_4_cascade_equiv,
    ``lem_3_5_nested_keys,
    ``lem_3_6_spine_accounting,
    ``lem_3_7_emptying_sim,
    ``lem_3_8_folded_laws,
    -- §4 Bounded-Gap Cascades (3)
    ``thm_4_1_mod2_cascade,
    ``prop_4_2_right_reach,
    ``lem_4_3_preorder_global,
    -- §5 Scale-Tree Contraction Pass (13)
    ``thm_5_2_mod3_pass,
    ``obs_5_3_scale_floor,
    ``lem_5_4_tree_weights,
    ``fact_5_5_ultrametric,
    ``lem_5_6_bucket_leaf,
    ``lem_5_7_bucket_up,
    ``lem_5_8_bucket_eq_intra,
    ``lem_5_9_eq_post,
    ``lem_5_10_eq_escape,
    ``lem_5_11_eq_quotient,
    ``lem_5_12_eq_gaps,
    ``lem_5_13_bucket_eq_exit,
    ``lem_5_14_bucket_down,
    -- §6 BuildScaleTree (3)
    ``thm_6_1_mod4_contraction,
    ``obs_6_2_build_valid,
    ``lem_6_3_build_scale_tree,
    -- §7 Dyadic Frontier (1)
    ``obs_7_1_dyadic_collapse,
    -- App. A (2)
    ``lem_A_1_ack_basic,
    ``prop_A_2_lob_wainer,
    -- App. C (1)
    ``lem_C_1_cascade_potentials
  ]
  unless targets.size == 36 do
    throwError "Expected 36 target theorems, got {targets.size}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in targets do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom in {name}: {axiomName}"
    logInfo m!"{name} uses only standard Lean axioms: {axioms}"
  logInfo m!"All {targets.size} theorems verified with standard Lean axioms only."
