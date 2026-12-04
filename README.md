# Breaking All Iterated Inverse-Ackermann Bounds for the Deque Conjecture on Splay Trees

**Authors:** Vahab Mirrokni, David P. Woodruff, Sorrachai Yingchareonthawornchai, and Goran Zuzic

Complete Lean 4 (`v4.35.0`) formal verification of the $O((m + n) \alpha_\omega(m + n))$ rotation upper bound for Tarjan's Deque Conjecture on splay trees, aligned to `main_v4.tex` and built on [AlgoLib (`v4.35.0`)](https://github.com/cslib-community/AlgoLib).

- **Paper snapshot (previous `v2` copy bundled on `main`):** [`paper/paper.pdf`](paper/paper.pdf) (kept untouched on this branch; see branch `v4-align` for `main_v4.tex` alignment)
- **Minimal Main Specification:** [`ChallengeMain.lean`](ChallengeMain.lean) (definitions: [`Challenge/MainDefinitions.lean`](Challenge/MainDefinitions.lean); proof: [`SolutionMain.lean`](SolutionMain.lean))
- **Full 42-Helper Blueprint (`main_v4.tex`):** [`ChallengeHelpers.lean`](ChallengeHelpers.lean) (definitions: [`Challenge/V4Definitions.lean`](Challenge/V4Definitions.lean) extending [`Challenge/HelperDefinitions.lean`](Challenge/HelperDefinitions.lean); proof: [`SolutionHelpers.lean`](SolutionHelpers.lean))
- **Self-Contained 82-Line Statement (`main_v4.tex`, Appendix F):** [`ChallengeStandalone.lean`](ChallengeStandalone.lean) (equivalence with `ChallengeMain.lean`: [`CheckStandalone.lean`](CheckStandalone.lean))

## Paper (`main_v4.tex`) ↔ Lean 4 Correspondence

Every numbered theorem, proposition, lemma, fact, observation, and key equation in `main_v4.tex` has a matching Lean 4 declaration (`45` verified theorems total: `3` in `ChallengeMain.lean`, `42` in `ChallengeHelpers.lean`). All one-sided process statements quantify over `OneSidedProcess P` (literal Definition 3.1, with **no** baked-in `hKLBound` assumption); the upper-spine step bound $\kappa \le 2P - 2 < 2P$ (`eq:K-budget`) is proved directly in `eq_3_K_budget`.

| Paper Section (`main_v4.tex`) | Verified Statements | Blueprint & Proof Modules |
| :--- | :--- | :--- |
| **§1** (Main theorem & $\alpha_\omega$) | Theorem 1.3 (`thm_1_3_main`, `thm_1_3_main_total`, `deque_ordinal_omega_ackermann_bound`), Fact 1.2 (`prop_1_2_omega_properties`, incl. $x = 0$ convention) | [`ChallengeMain.lean`](ChallengeMain.lean), [`SolutionMain.lean`](SolutionMain.lean), [`Solution/V4MainAndTree.lean`](Solution/V4MainAndTree.lean), [`Solution/Ackermann.lean`](Solution/Ackermann.lean), [`Solution/V3Bridge.lean`](Solution/V3Bridge.lean) |
| **§2** (Warm-Up) | Lemma 2.1 (`lem_2_1_one_scale`), Prop. 2.2 (`prop_2_2_alpha_star`, incl. $2J < P^2$ and $+7P$/$+100P$), flat height-1 loop $\alpha^{**}$ (`warmup_height1_flat_bound`), height-2 reset trace (`warmup_reset_trace_r2`) | [`Solution/V4MainAndTree.lean`](Solution/V4MainAndTree.lean), [`Solution/V3Bridge.lean`](Solution/V3Bridge.lean) |
| **§3** (One-sided process & reduction) | Def. 3.1 invariants & Eq. `(3.1)` $\kappa < 2P$ (`eq_3_K_budget`), Theorem 3.2 (`thm_3_2_mod1_reduction`, $C_{\mathrm{red}} = 11$), Fact 3.3 (`fact_3_3_bst_projection`), Lemmas 3.4–3.8 (`lem_3_4_cascade_equiv`–`lem_3_8_folded_laws`, incl. polymorphic reverse-spine init & `PUSH`/`SHIFT` anchor invariance) | [`Solution/V4OneSided.lean`](Solution/V4OneSided.lean), [`Solution/EmptyingMod1.lean`](Solution/EmptyingMod1.lean), [`Solution/BSTProjections.lean`](Solution/BSTProjections.lean), [`Solution/KeyAssignmentSpine.lean`](Solution/KeyAssignmentSpine.lean), [`Solution/FoldedLaws.lean`](Solution/FoldedLaws.lean) |
| **§4** (Cascades with gaps) | Theorem 4.1 (`thm_4_1_mod2_cascade`, sharp `thm_4_1_mod2_cascade_18` with $6(\Delta+3)N \le 18(\Delta+1)N$), Prop. 4.2 (`prop_4_2_right_reach`, arbitrary finite key sets over any `LinearOrder α`), Lemma 4.3 (`lem_4_3_preorder_global_eq`, exact equality $G(B') = G(B)$ at $D = 1$) | [`Solution/V4Cascades.lean`](Solution/V4Cascades.lean), [`Solution/Cascades.lean`](Solution/Cascades.lean), [`Solution/TamariPreorder.lean`](Solution/TamariPreorder.lean) |
| **§5** (Multi-scale pass) | Theorem 5.2 (`thm_5_2_mod3_pass`, $C_{\mathrm{pass}} = 1030$), Obs. 5.3 (`obs_5_3_scale_floor`, incl. $|\mathcal{P}_\ell| \le P/(w_\ell i_\ell^2)$ and $2 \le K_X \le A_{i_\ell}(1)$), Lemma 5.4 (`lem_5_4_tree_weights`), Fact 5.5 (`fact_5_5_ultrametric`), 4-way partition (`v4_rotation_partition`), Lemmas 5.6–5.14 (`lem_5_6_bucket_leaf`, `lem_5_7_bucket_climbing` incl. Part 1, `lem_5_8_bucket_eq_intra`, `lem_5_9_eq_post`, `lem_5_10_eq_escape`, `lem_5_11_b3_quotient` incl. Part 3 & single-rot equality, `lem_5_12_b3_gaps` for all gaps with $< 15P$ witnesses, `lem_5_13_bucket_same_scale` incl. lead exits, `lem_5_14_bucket_descending`) | [`Solution/V4Pass.lean`](Solution/V4Pass.lean), [`Solution/ScaleWeights.lean`](Solution/ScaleWeights.lean), [`Solution/BucketLeafB1.lean`](Solution/BucketLeafB1.lean), [`Solution/BucketB3PostEscape.lean`](Solution/BucketB3PostEscape.lean), [`Solution/BucketB3GapsExit.lean`](Solution/BucketB3GapsExit.lean), [`Solution/BucketB2Pass.lean`](Solution/BucketB2Pass.lean) |
| **§6** (Building the tree & final proof) | Theorem 6.1 (`thm_6_1_mod4_contraction`, exact height $r$), Obs. 6.2 (`obs_6_2_build_valid`, incl. `W = pathWeight addr` on every call), Lemma 6.3 (`lem_6_3_build_scale_tree`), Eq. `(6.1)` (`eq_6_J_final`, $J(H) \le 11337\,P\,\alpha_\omega(P)$ via Prop. 2.2) | [`Solution/V4MainAndTree.lean`](Solution/V4MainAndTree.lean), [`Solution/Contraction.lean`](Solution/Contraction.lean), [`Solution/V3Bridge.lean`](Solution/V3Bridge.lean) |
| **§7** (Dyadic frontier) | Prop. 7.1 (`obs_7_1_dyadic_collapse`, v4 4-way partition) | [`Solution/ScaleWeights.lean`](Solution/ScaleWeights.lean), [`Solution/V4OneSided.lean`](Solution/V4OneSided.lean) |
| **App. A** ($\alpha_\omega$ & Löb–Wainer) | Lemma A.1 (`lem_A_1_ack_basic`), Prop. A.2 (`prop_A_2_lob_wainer`) | [`Solution/Ackermann.lean`](Solution/Ackermann.lean), [`Solution/V3Bridge.lean`](Solution/V3Bridge.lean) |
| **App. B** (Folding bijection) | Lemma B.1 (`lem_B_1_fold_steps`, both directions + tree bijection + exact per-`POP` rotation identity) | [`Solution/V4OneSided.lean`](Solution/V4OneSided.lean), [`Solution/EmptyingMod1.lean`](Solution/EmptyingMod1.lean) |
| **App. C** (Cascade proofs) | Lemma C.1 (`lem_C_1_cascade_potentials`), Lemma C.2 (`lem_C_2_summary_general`, general $D \ge 1$) | [`Solution/Cascades.lean`](Solution/Cascades.lean), [`Solution/TamariPreorder.lean`](Solution/TamariPreorder.lean) |
| **App. D** (Previous rotation) | Lemma D.1 (`lem_D_1_prev_rotation`, incl. $z' \le z$ and injectivity of both maps) | [`Solution/V4OneSided.lean`](Solution/V4OneSided.lean), [`Solution/FoldedLaws.lean`](Solution/FoldedLaws.lean) |

Neither `SolutionMain` nor `SolutionHelpers` (nor any `Solution.*` module) imports `ChallengeMain`, `ChallengeHelpers`, or `ChallengeStandalone`.

> **Constant note:** `Solution/V4Cascades.lean` certifies the sharp Appendix C cascade bound $6(\Delta + 3)N \le 18(\Delta + 1)N$ ($C_{\mathrm{casc}} = 18$), giving pass constant $C_{\mathrm{pass}} = 18 \cdot 18 + 706 = 1030$. `SolutionMain.lean` follows the exact Section 6 closing proof of `main_v4.tex` (one pass over a height-$r$ scale tree with $r = \alpha_\omega(P)$ followed by Prop. 2.2 inside leaf blocks of size $< 2^{216^r}$), witnessing $J(H) \le 11337\,P\,\alpha_\omega(P)$ (`eq_6_J_final`), $C = 22674$ for `thm_1_3_main`, and $C = 45348$ for `thm_1_3_main_total`. (The alternative height-1 second pass + bisection route in `Solution/TopAssembly.lean` remains untouched and yields $C = 5572$ with $C_{\mathrm{casc}} = 32$, or $4564$ with $C_{\mathrm{casc}} = 18$.)

## Repository Layout

```text
paper/
  paper.pdf                    Previous manuscript snapshot (untouched)
  main.tex                     LaTeX source snapshot
  references.bib               BibTeX bibliography
ChallengeMain.lean             Minimal main challenge (Theorem 1.3: deletion-sensitive, total, BST ℤ)
ChallengeHelpers.lean          Helper blueprint (all 42 statements across §§1–7, Apps. A–D)
Challenge/
  MainDefinitions.lean         Minimal splay-deque & α_ω definitions using AlgoLib
  HelperDefinitions.lean       Intermediate helper structures & predicates
  Definitions.lean             Shared re-export of MainDefinitions + HelperDefinitions
  V4Definitions.lean           Pure definitions for main_v4.tex (OneSidedProcess without hKLBound, v4 partition, BuildCallTrace)
SolutionMain.lean              Proves all 3 main theorems in ChallengeMain (via Section 6 proof)
SolutionHelpers.lean           Proves all 42 helper theorems in ChallengeHelpers
Solution/                      Modular proof development (16 core modules + V3Bridge + V4{OneSided,Cascades,Pass,MainAndTree})
CheckSolution.lean             Axiom and import audit across all 45 proved theorems
ChallengeStandalone.lean       Self-contained 82-line statement of Theorem 1.3 (Appendix F, byte-identical)
CheckStandalone.lean           Proves the ChallengeStandalone statement equivalent to thm_1_3_main
comparator.json                Comparator config (ChallengeMain vs SolutionMain)
comparator_helpers.json        Comparator config (ChallengeHelpers vs SolutionHelpers)
```

## Build & Verify

Requires [Lean `4.35.0`](https://lean-lang.org/install/) (configured automatically via [`lean-toolchain`](lean-toolchain)):

```sh
lake build
```

To replay the proofs in Lean's external kernel (`leanchecker`) via `comparator` (requires Linux `bubblewrap`) and run the axiom/import and standalone checks:

```sh
# Minimal main challenge (ChallengeMain vs SolutionMain, 3 theorems):
lake comparator --config=comparator.json

# All 42 helper theorems (ChallengeHelpers vs SolutionHelpers):
lake comparator --config=comparator_helpers.json

# Standard axioms (propext, Quot.sound, Classical.choice) and zero blueprint imports:
lake env lean CheckSolution.lean

# Appendix F statement (ChallengeStandalone) is equivalent to thm_1_3_main and holds:
lake env lean CheckStandalone.lean
```
