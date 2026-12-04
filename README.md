# Breaking All Iterated Inverse-Ackermann Bounds for the Deque Conjecture on Splay Trees

**Authors:** Vahab Mirrokni, David P. Woodruff, Sorrachai Yingchareonthawornchai, and Goran Zuzic

Complete Lean 4 (`v4.35.0`) formal verification of the $O((m + n) \alpha_\omega(m + n))$ rotation upper bound for Tarjan's Deque Conjecture on splay trees, aligned to `main_v3.tex` and built on [AlgoLib (`v4.35.0`)](https://github.com/cslib-community/AlgoLib).

- **Paper snapshot (previous `v2` copy bundled on `main`):** [`paper/paper.pdf`](paper/paper.pdf) (kept untouched on this branch; see branch `v3-align` for `main_v3.tex` alignment)
- **Minimal Main Specification:** [`ChallengeMain.lean`](ChallengeMain.lean) (definitions: [`Challenge/MainDefinitions.lean`](Challenge/MainDefinitions.lean); proof: [`SolutionMain.lean`](SolutionMain.lean))
- **Full 34-Helper Blueprint (`main_v3.tex`):** [`ChallengeHelpers.lean`](ChallengeHelpers.lean) (definitions: [`Challenge/HelperDefinitions.lean`](Challenge/HelperDefinitions.lean); proof: [`SolutionHelpers.lean`](SolutionHelpers.lean))
- **Self-Contained 82-Line Statement (`main_v3.tex`, Appendix D):** [`ChallengeStandalone.lean`](ChallengeStandalone.lean) (equivalence with `ChallengeMain.lean`: [`CheckStandalone.lean`](CheckStandalone.lean))

## Paper (`main_v3.tex`) ↔ Lean 4 Correspondence

Every numbered proposition, lemma, fact, observation, theorem, and Section 2 warm-up bound in `main_v3.tex` matches its Lean 4 declaration 1-to-1 (`36` verified theorems total: `2` in `ChallengeMain.lean`, `34` in `ChallengeHelpers.lean`):

| Paper Section (`main_v3.tex`) | Verified Statements | Blueprint & Proof Modules |
| :--- | :--- | :--- |
| **§1** (Main theorem & $\alpha_\omega$) | Theorem 1.3 (`thm_1_3_main`, `deque_ordinal_omega_ackermann_bound`), Prop. 1.2 (`prop_1_2_omega_properties`, incl. $x = 0$ convention) | [`ChallengeMain.lean`](ChallengeMain.lean), [`ChallengeHelpers.lean`](ChallengeHelpers.lean), [`Solution/TopAssembly.lean`](Solution/TopAssembly.lean), [`Solution/Ackermann.lean`](Solution/Ackermann.lean), [`Solution/V3Bridge.lean`](Solution/V3Bridge.lean) |
| **§2** (Warm-Up) | Pettie's $\alpha^*$ bound (`warmup_pettie_alpha_star`), flat height-1 loop $\alpha^{**}$ (`warmup_height1_flat_bound`), height-2 weight reset trace `fig:reset-trace` (`warmup_reset_trace_r2`) | [`Solution/V3Bridge.lean`](Solution/V3Bridge.lean) |
| **§3 & App. B** (Folded `POP` reduction) | Theorem 3.2 (`thm_3_2_mod1_reduction`, explicit $C_{\mathrm{red}} = 11$), Fact 3.3 (`fact_3_3_bst_projection`), Lemmas 3.4–3.8 (`lem_3_4_cascade_equiv`–`lem_3_8_folded_laws`) | [`Solution/EmptyingMod1.lean`](Solution/EmptyingMod1.lean), [`Solution/BSTProjections.lean`](Solution/BSTProjections.lean), [`Solution/KeyAssignmentSpine.lean`](Solution/KeyAssignmentSpine.lean), [`Solution/FoldedLaws.lean`](Solution/FoldedLaws.lean), [`Solution/V3Bridge.lean`](Solution/V3Bridge.lean) |
| **§4** (Bounded-gap right cascades) | Theorem 4.1 (`thm_4_1_mod2_cascade`), Prop. 4.2 (`prop_4_2_right_reach`), Lemma 4.3 (`lem_4_3_preorder_global`) | [`Solution/Cascades.lean`](Solution/Cascades.lean), [`Solution/TamariPreorder.lean`](Solution/TamariPreorder.lean) |
| **§5** (Multi-scale contraction pass) | Theorem 5.2 (`thm_5_2_mod3_pass`), Obs. 5.3 (`obs_5_3_scale_floor`), Lemma 5.4 (`lem_5_4_tree_weights`, incl. per-depth $\le 2^{-\delta}$), Fact 5.5 (`fact_5_5_ultrametric`), Lemmas 5.6–5.14 (`lem_5_6_bucket_leaf`–`lem_5_14_bucket_down`) | [`Solution/ScaleWeights.lean`](Solution/ScaleWeights.lean), [`Solution/BucketLeafB1.lean`](Solution/BucketLeafB1.lean), [`Solution/BucketB3PostEscape.lean`](Solution/BucketB3PostEscape.lean), [`Solution/BucketB3GapsExit.lean`](Solution/BucketB3GapsExit.lean), [`Solution/BucketB2Pass.lean`](Solution/BucketB2Pass.lean), [`Solution/V3Bridge.lean`](Solution/V3Bridge.lean) |
| **§6** (`BuildScaleTree` & contraction) | Theorem 6.1 (`thm_6_1_mod4_contraction`, explicit $C_0 = 6$), Obs. 6.2 (`obs_6_2_build_valid`), Lemma 6.3 (`lem_6_3_build_scale_tree`) | [`Solution/Contraction.lean`](Solution/Contraction.lean), [`Solution/V3Bridge.lean`](Solution/V3Bridge.lean) |
| **§7** (Dyadic frontier) | Obs. 7.1 (`obs_7_1_dyadic_collapse`) | [`Solution/ScaleWeights.lean`](Solution/ScaleWeights.lean) |
| **App. A** ($\alpha_\omega$ & Löb–Wainer) | Lemma A.1 (`lem_A_1_ack_basic`, incl. $A_k(1) \ge 2^{2^k}$ for $k \ge 4$), Prop. A.2 (`prop_A_2_lob_wainer`) | [`Solution/Ackermann.lean`](Solution/Ackermann.lean), [`Solution/V3Bridge.lean`](Solution/V3Bridge.lean) |
| **App. C** (Left-depth potentials) | Lemma C.1 (`lem_C_1_cascade_potentials`) | [`Solution/Cascades.lean`](Solution/Cascades.lean) |

Neither `SolutionMain` nor `SolutionHelpers` (nor any `Solution.*` module) imports `ChallengeMain`, `ChallengeHelpers`, or `ChallengeStandalone`.

> **Constant note:** In `main_v3.tex`, Theorem 4.1 (`thm:mod2-cascade`) establishes $C_{\mathrm{casc}} \le 18$, whereas `Solution/Cascades.lean` certifies the weaker existential witness $C_{\mathrm{casc}} = 32$ (giving $C_{\mathrm{pass}} = 1282$ and $C = 5572$ inside `SolutionMain.lean` rather than the paper's $C_{\mathrm{pass}} = 1099$ and $C = 4840$). Lemmas 5.13 and 5.14 are verified parametrically in `C_casc` for both the sharp twenty-fifths bounds and the rounded integer bounds of `main_v3.tex` (and include the conditional bounds `< 544 P` / `< 550 r P` under `C_casc ≤ 18`).

## Repository Layout

```text
paper/
  paper.pdf                    Previous manuscript snapshot (untouched on branch v3-align)
  main.tex                     LaTeX source snapshot
  references.bib               BibTeX bibliography (47 entries)
ChallengeMain.lean             Minimal main challenge (Theorem 1.3 + BST ℤ bound)
ChallengeHelpers.lean          Helper blueprint (all 34 statements across §§1–7, Apps. A & C)
Challenge/
  MainDefinitions.lean         Minimal splay-deque & α_ω definitions using AlgoLib
  HelperDefinitions.lean       Intermediate helper structures & predicates
  Definitions.lean             Shared re-export of MainDefinitions + HelperDefinitions
SolutionMain.lean              Proves both main theorems in ChallengeMain
SolutionHelpers.lean           Proves all 34 helper theorems in ChallengeHelpers
Solution/                      Modular proof development (16 core modules + V3Bridge.lean)
CheckSolution.lean             Axiom and import audit across all 36 proved theorems
ChallengeStandalone.lean       Self-contained 82-line statement of Theorem 1.3 (Appendix D)
CheckStandalone.lean           Proves the ChallengeStandalone statement equivalent to ChallengeMain's
comparator.json                Comparator config (ChallengeMain vs SolutionMain)
comparator_helpers.json        Comparator config (ChallengeHelpers vs SolutionHelpers)
```

## Build & Verify

Requires [Lean `4.35.0`](https://lean-lang.org/install/) (configured automatically via [`lean-toolchain`](lean-toolchain)):

```sh
lake update
lake exe cache get
lake build
```

To replay the proofs in Lean's external kernel (`leanchecker`) via `comparator` (requires Linux `bubblewrap`; pass `--inadvisably-no-sandbox` on macOS for trusted local builds) and run the axiom/import audit:

```sh
# Minimal main challenge (ChallengeMain vs SolutionMain):
lake comparator

# All 34 helper theorems (ChallengeHelpers vs SolutionHelpers):
lake comparator --config=comparator_helpers.json

# Standard axioms (propext, Quot.sound, Classical.choice) and zero blueprint imports:
lake env lean -DwarningAsError=true CheckSolution.lean

# Appendix D statement (ChallengeStandalone) is equivalent to ChallengeMain's and holds:
lake build CheckStandalone
```
