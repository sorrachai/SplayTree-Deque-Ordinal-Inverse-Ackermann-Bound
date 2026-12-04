module

public import Challenge.HelperDefinitions

/-!
# Definitions for `main_v4.tex` Alignment (`Challenge.V4Definitions`)

Pure definition-only extension of `Challenge.HelperDefinitions` (zero theorems, zero `sorry`),
adding the `main_v4.tex` concepts without modifying any existing `Challenge/*Definitions.lean`
file (so all cached `.olean`s remain valid):

* **Section 3 (`def:folded-pop`)**: `FoldedOp.ValidMinimal`, `ValidOneSidedProcessOps`, and
  `OneSidedProcess P` — literal Definition 3.1 with **no** baked-in `hKLBound` (`κ < 2P`)
  field and **no** redundant boundary-on-spine precondition on `push`/`pop`. Also
  `upperSpine`, `rootHasNoRightChild`, `foldedPopPairs`, `RevSpineOp` (arbitrary linear
  order for Lemma 3.7(1)), and `spineUnfoldOp` / `spineUnfoldOpList` (converse of Lemma B.1).
* **Section 4 (`prop:right-reach`, `lem:preorder-global`)**: `rightReachOpt` (arbitrary key
  type `α`) and `blockRootSummaryBST` (block-indexed `D = 1` summary BST `G(B)`).
* **Section 5 (`subsec:bucket-defs`–`subsec:rdown`)**: the `main_v4.tex` 4-way rotation
  partition (`leafRotations`, `climbingRotations`, `sameScaleRotations`,
  `descendingRotations`) and sub-classifications on both `FoldedPopProcess` (directly in
  terms of `bLeafExit`, `bLeafAct`, `b1`, `bLeafPre`, `b3`, `b2`) and `OneSidedProcess`
  (directly in terms of `λ(e) = sep(s, x)` and `ρ(e) = sep(x, y)`), plus `ScaleTree.height`
  and `ScaleTree.IsProperAncestor`.
* **Section 6 (`obs:build-valid`)**: `BuildInternalLoopStep` and `BuildCallTrace` capturing
  the node address `addr`, height `q`, weight `W`, and input block size `S_in` of every
  recursive call of `BuildScaleTree`.
-/

@[expose] public section

variable {α : Type}

namespace SplayTree

open BinaryTree


/-! ## 1. Section 3 & Appendix B: Literal One-Sided Processes (No `hKLBound`) -/

/-- Reverse-spine construction step on an arbitrary linear order `α` (Lemma 3.7(1)):
insert a new smallest key at the root, or perform a left rotation at the root. -/
inductive RevSpineOp (α : Type) where
  | push (w : α) : RevSpineOp α
  | rotLeftRoot : RevSpineOp α
  deriving DecidableEq, Repr

/-- Validity of a `RevSpineOp` on a BST `t : BinaryTree α`. -/
def RevSpineOp.Valid [LinearOrder α] (t : BinaryTree α) : RevSpineOp α → Prop
  | .push w => ∀ k ∈ t, w < k
  | .rotLeftRoot => 2 ≤ (rightSpine t).length

/-- State transition of a `RevSpineOp`. -/
def RevSpineOp.step (t : BinaryTree α) : RevSpineOp α → BinaryTree α
  | .push w => SplayTree.push t w
  | .rotLeftRoot => BinaryTree.rotateLeft t

/-- Validity of a list of `RevSpineOp`s starting from `t`. -/
def ValidRevSpineOps [LinearOrder α] : BinaryTree α → List (RevSpineOp α) → Prop
  | _, [] => True
  | t, op :: rest => op.Valid t ∧ ValidRevSpineOps (op.step t) rest

/-- The root of `t` has no right child (invariant of Definition 3.1). -/
def rootHasNoRightChild : BinaryTree α → Prop
  | .nil => True
  | .node _ _ r => r = .nil

/-- Upper spine of `(t, b?)`: the boundary `b` and all left-spine vertices above `b`
(in increasing key order, empty when `b? = none`). -/
def upperSpine (t : BinaryTree ℕ) (b? : Option ℕ) : List ℕ :=
  match b? with
  | none => []
  | some b => (leftSpine t).dropWhile (· ≠ b)

/-- Minimal step validity matching Definition 3.1 (`def:folded-pop`) of `main_v4.tex` literally:
does **not** assume the boundary-on-left-spine or empty-iff-none invariants in `.push`/`.pop`/`.shift`
(those are proved inductively in `eq_3_K_budget`). -/
def FoldedOp.ValidMinimal (P : ℕ) (st : BinaryTree ℕ × Option ℕ) : FoldedOp → Prop
  | .push w =>
    1 ≤ w ∧ w ≤ P ∧ ∀ k ∈ st.1, w < k
  | .shift =>
    ∃ b, st.2 = some b ∧ rootKey? st.1 ≠ some b
  | .upperRot u v =>
    ∃ b r, st.2 = some b ∧ rootKey? st.1 = some r ∧
      b ≤ u ∧ u < v ∧ v < r ∧ u ∈ leftSpine st.1 ∧ v ∈ leftSpine st.1 ∧
      IsRightRotEdge st.1 u v
  | .pop s =>
    st.1 ≠ .nil ∧ st.1.minKey? = some s

/-- Every step in `steps` satisfies `FoldedOp.ValidMinimal` starting from `st`. -/
def ValidOneSidedProcessOps (P : ℕ) : (BinaryTree ℕ × Option ℕ) → List FoldedOp → Prop
  | _, [] => True
  | st, op :: rest => op.ValidMinimal P st ∧ ValidOneSidedProcessOps P (op.step st) rest

/-- **One-Sided Process** `H` of size `P` (Definition 3.1, `def:folded-pop`, of `main_v4.tex`):
exact counterpart of `FoldedPopProcess P` with **no** `hKLBound` field (`κ < 2P` is proved
as a theorem, `eq_3_K_budget`, directly from the definition). -/
structure OneSidedProcess (P : ℕ) where
  steps : List FoldedOp
  hValid : ValidOneSidedProcessOps P (.nil, none) steps
  hEndEmpty : steps.foldl FoldedOp.step (.nil, none) = (.nil, none)
  hPushCount :
    (steps.filterMap (fun | .push w => some w | _ => none)).length = P
  hPopSeq :
    steps.filterMap (fun | .pop s => some s | _ => none) = List.range' 1 P

/-- Number of `SHIFT` steps in `proc`. -/
def OneSidedProcess.kShift {P : ℕ} (proc : OneSidedProcess P) : ℕ :=
  (proc.steps.filter (fun | .shift => true | _ => false)).length

/-- Number of `UPPERROT` steps in `proc`. -/
def OneSidedProcess.kRot {P : ℕ} (proc : OneSidedProcess P) : ℕ :=
  (proc.steps.filter (fun | .upperRot _ _ => true | _ => false)).length

/-- Total number `κ` of `SHIFT` and `UPPERROT` steps in `proc` (`eq:K-budget`). -/
def OneSidedProcess.kappa {P : ℕ} (proc : OneSidedProcess P) : ℕ :=
  proc.kShift + proc.kRot

/-- State `(H_τ, β(τ))` after `τ` steps of `proc`. -/
def OneSidedProcess.stateAt {P : ℕ} (proc : OneSidedProcess P) (τ : ℕ) :
    BinaryTree ℕ × Option ℕ :=
  (proc.steps.take τ).foldl FoldedOp.step (.nil, none)

/-- Folded BST `H_τ` after `τ` steps of `proc`. -/
def OneSidedProcess.treeAt {P : ℕ} (proc : OneSidedProcess P) (τ : ℕ) : BinaryTree ℕ :=
  (proc.stateAt τ).1

/-- Boundary vertex `β(τ)` after `τ` steps of `proc`. -/
def OneSidedProcess.b1At {P : ℕ} (proc : OneSidedProcess P) (τ : ℕ) : Option ℕ :=
  (proc.stateAt τ).2

/-- Step index `τ` at which `POP(s)` executes. -/
def OneSidedProcess.popStepIdx {P : ℕ} (proc : OneSidedProcess P) (s : ℕ) : ℕ :=
  proc.steps.findIdx (fun op => op == .pop s)

/-- Step index `ins(u)` at which `PUSH(u)` executes. -/
def OneSidedProcess.insStep {P : ℕ} (proc : OneSidedProcess P) (u : ℕ) : ℕ :=
  proc.steps.findIdx (fun op => op == .push u)

/-- Set of all pop rotations of `proc` (Definition 3.1). -/
def OneSidedProcess.rInt {P : ℕ} (proc : OneSidedProcess P) : Finset InternalPopRot :=
  (collectFoldedPopRots 0 (.nil, none) proc.steps).toFinset

/-- Cost `J(H) = |rInt|` of `proc` (Definition 3.1). -/
def OneSidedProcess.J {P : ℕ} (proc : OneSidedProcess P) : ℕ :=
  proc.rInt.card

/-- Successor rotation `e⁺` of `e` within the same `POP(s)` step, or `none` if `e` is top. -/
def OneSidedProcess.nextCascadeRot? {P : ℕ} (proc : OneSidedProcess P)
    (e : InternalPopRot) : Option InternalPopRot :=
  (collectFoldedPopRots 0 (.nil, none) proc.steps).find?
    (fun e' => e'.stepIdx == e.stepIdx && e'.j == e.j + 1)

/-- Basic pop rotations of `proc` (Lemma D.1, `lem:prev-rotation`). -/
def OneSidedProcess.mBase {P : ℕ} (proc : OneSidedProcess P) : Finset InternalPopRot :=
  proc.rInt.filter (fun e =>
    let earlier := proc.rInt.filter (fun e' => e'.x = e.x ∧ e'.stepIdx < e.stepIdx)
    earlier = ∅ ∨
      (let prevIdx := earlier.sup InternalPopRot.stepIdx
       (∃ ePrev ∈ earlier, ePrev.stepIdx = prevIdx ∧ ePrev.j = ePrev.h) ∨
         (∃ τ ∈ Finset.Ioo prevIdx e.stepIdx,
           (proc.steps[τ]?).any (FoldedOp.isUpperRotOf e.x) = true)))

/-- The list of `h = ⌊(k - 1)/2⌋` right-rotation pairs `[v_1, v_2], ..., [v_{2h-1}, v_{2h}]`
performed by a folded `POP` on state `st` (Lemma B.1). -/
def foldedPopPairs (st : BinaryTree ℕ × Option ℕ) : List (ℕ × ℕ) :=
  match st.2 with
  | none => []
  | some b =>
    let sub := takeThrough (leftSpine st.1) b
    let k := sub.length - 1
    let h := (k - 1) / 2
    (adjacentPairs sub.tail).take h

/-- Unfold a single `FoldedOp` on state `st = (H_τ, β(τ))` into the corresponding `OneSidedOp`
on the unfolded tree `spineUnfoldTree st.1 st.2` (converse direction of Lemma B.1). -/
def spineUnfoldOp (st : BinaryTree ℕ × Option ℕ) : FoldedOp → OneSidedOp
  | .push w => .push w
  | .shift => .rightSpineLeftRot 1
  | .upperRot u _ =>
    let us := upperSpine st.1 st.2
    .rightSpineLeftRot (us.findIdx (· == u) + 2)
  | .pop s => .pop s

/-- Unfold a sequence of `FoldedOp` steps starting from state `st` (converse of `spineFoldOpList`,
Lemma B.1). -/
def spineUnfoldOpList : (BinaryTree ℕ × Option ℕ) → List FoldedOp → List OneSidedOp
  | _, [] => []
  | st, op :: rest => spineUnfoldOp st op :: spineUnfoldOpList (op.step st) rest


/-! ## 2. Section 4: General Right-Reach and Block-Root Summary BST (`D = 1`) -/

/-- Polymorphic right-reach `R_T(v) = max V(T_v)` as an `Option α` (`none` iff `v ∉ T`). -/
def rightReachOpt [LinearOrder α] (t : BinaryTree α) (v : α) : Option α :=
  (subtreeAtKey t v).maxKey?

/-- Polymorphic right-reach comparison `R_{t₁}(v) ≤ R_{t₂}(v)` on shared keys `v ∈ t₁`. -/
def RightReachLe [LinearOrder α] (t₁ t₂ : BinaryTree α) : Prop :=
  ∀ v ∈ t₁, ∃ r₁ r₂ : α,
    rightReachOpt t₁ v = some r₁ ∧ rightReachOpt t₂ v = some r₂ ∧ r₁ ≤ r₂

/-- Tree of block roots `G(B)` (`D = 1`, Lemma 4.3 `lem:preorder-global`), regarded as a BST
whose nodes are the 1-indexed block numbers `{1, ..., K}`. -/
noncomputable def blockRootSummaryBST (B : BinaryTree ℕ) (blocks : List IntervalBlock) :
    BinaryTree ℕ :=
  (preorderSummaryBST B blocks 1).map (subblockIndex1 blocks)


/-! ## 3. Section 5: `main_v4.tex` 4-Way Rotation Partition & Sub-Classes -/

/-- Height of a `ScaleTree`: the maximum depth of any leaf (`def:scale-tree`). -/
def ScaleTree.height (T : ScaleTree) : ℕ :=
  (T.leafEntries.map (fun e => e.2.length)).foldr max 0

/-- `ν₁` is a proper ancestor of `ν₂` in a `ScaleTree` (strict prefix of 1-indexed child paths). -/
def ScaleTree.IsProperAncestor (ν₁ ν₂ : List ℕ) : Prop :=
  ν₁ <+: ν₂ ∧ ν₁ ≠ ν₂

/-! ### 3a. `FoldedPopProcess` v4 grouping (directly in terms of existing v2/v3 buckets) -/

/-- v4 leaf rotations `ℛ_leaf := bLeafExit ∪ bLeafAct` (`λ(e) = ρ(e) = M + 1`). -/
def leafRotations {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  bLeafExit P proc chain ∪ bLeafAct P proc chain

/-- v4 climbing rotations `ℛ_↑ := b1 ∪ bLeafPre` (`λ(e) < ρ(e)`). -/
def climbingRotations {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  b1 P proc chain ∪ bLeafPre P proc chain

/-- v4 terminal climbing rotations (`s1Set ∪ bLeafPre`). -/
def climbingTerminal {M : ℕ} (P : ℕ) (T : ScaleTree) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  s1Set P T proc chain ∪ bLeafPre P proc chain

/-- v4 entries into climbing rotations (`eEnter`). -/
def climbingEntries {M : ℕ} (P : ℕ) (T : ScaleTree) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  eEnter P T proc chain

/-- v4 same-scale rotations `ℛ_= := b3` (`λ(e) = ρ(e) ≤ M`). -/
def sameScaleRotations {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  b3 P proc chain

/-- v4 confined same-scale rotations (`b3Intra`). -/
def sameScaleConfined {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  b3Intra P proc chain

/-- v4 exiting same-scale rotations (`b3Exit`). -/
def sameScaleExiting {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  b3Exit P proc chain

/-- v4 core exits (`b3ExitAct`). -/
def sameScaleCoreExit {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  b3ExitAct P proc chain

/-- v4 late exits (`b3ExitPost`). -/
def sameScaleLateExit {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  b3ExitPost P proc chain

/-- v4 lead exits of phase `p` of parent block `X` at scale `ℓ` (`leadExitSet`). -/
def sameScaleLeadExit {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p : ℕ) :
    Finset InternalPopRot :=
  leadExitSet P proc chain ℓ X p

/-- v4 descending rotations `ℛ_↓ := b2` (`λ(e) > ρ(e)`). -/
def descendingRotations {M : ℕ} (P : ℕ) (proc : FoldedPopProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  b2 P proc chain

/-! ### 3b. `OneSidedProcess` v4 buckets & phase summaries (no `hKLBound` dependency) -/

/-- Left scale `λ(e) = sep(s, x)` of a pop rotation `e`. -/
def rotLeftScale {M : ℕ} (P : ℕ) (chain : Fin (M + 1) → List IntervalBlock)
    (e : InternalPopRot) : ℕ :=
  partSepScale P chain e.s e.x

/-- Right scale `ρ(e) = sep(x, y)` of a pop rotation `e`. -/
def rotRightScale {M : ℕ} (P : ℕ) (chain : Fin (M + 1) → List IntervalBlock)
    (e : InternalPopRot) : ℕ :=
  partSepScale P chain e.x e.y

/-- Leaf rotations `ℛ_leaf` (`λ(e) = ρ(e) = M + 1`) of a `OneSidedProcess`. -/
def OneSidedProcess.leafRotations {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  proc.rInt.filter (fun e => rotLeftScale P chain e = M + 1 ∧ rotRightScale P chain e = M + 1)

/-- Climbing rotations `ℛ_↑` (`1 ≤ λ(e) < ρ(e) ≤ M + 1`) of a `OneSidedProcess`. -/
def OneSidedProcess.climbingRotations {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  proc.rInt.filter (fun e =>
    let lam := rotLeftScale P chain e
    let rho := rotRightScale P chain e
    1 ≤ lam ∧ lam < rho ∧ rho ≤ M + 1)

/-- Same-scale rotations `ℛ_=` (`1 ≤ λ(e) = ρ(e) ≤ M`) of a `OneSidedProcess`. -/
def OneSidedProcess.sameScaleRotations {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  proc.rInt.filter (fun e =>
    let lam := rotLeftScale P chain e
    let rho := rotRightScale P chain e
    1 ≤ lam ∧ lam = rho ∧ rho ≤ M)

/-- Descending rotations `ℛ_↓` (`1 ≤ ρ(e) < λ(e) ≤ M + 1`) of a `OneSidedProcess`. -/
def OneSidedProcess.descendingRotations {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  proc.rInt.filter (fun e =>
    let lam := rotLeftScale P chain e
    let rho := rotRightScale P chain e
    1 ≤ rho ∧ rho < lam ∧ lam ≤ M + 1)

/-- Terminal climbing rotations of a `OneSidedProcess` (`subsec:rup`: `ρ(e) = M + 1`, or
(i) `z ∉ Q`, (ii) `e` is top, (iii) `e⁺ = (z, w, u)` with `w ∉ Q`). -/
def OneSidedProcess.climbingTerminal {M : ℕ} {P : ℕ} (T : ScaleTree) (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  (proc.climbingRotations chain).filter (fun e =>
    let lam := rotLeftScale P chain e
    let rho := rotRightScale P chain e
    if rho = M + 1 then True
    else
      let ν := lcaScaleTree T lam rho
      let m := mEnd T ν
      if hm : m ≤ M then
        let Q := blockAt (chain ⟨m, Nat.lt_succ_of_le hm⟩) e.y
        Q.hi < e.z ∨ e.j = e.h ∨
          (proc.nextCascadeRot? e).elim true (fun eNext => decide (Q.hi < eNext.y)) = true
      else True)

/-- Entries into climbing rotations of a `OneSidedProcess` (`subsec:rup`): pop rotations not in
`ℛ_↑ \ terminal` whose successor is in `ℛ_↑`. -/
def OneSidedProcess.climbingEntries {M : ℕ} {P : ℕ} (T : ScaleTree) (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  let nonTerm := proc.climbingRotations chain \ proc.climbingTerminal T chain
  (proc.rInt \ nonTerm).filter (fun e =>
    (proc.nextCascadeRot? e).elim false
      (fun eNext => decide (eNext ∈ proc.climbingRotations chain)) = true)

/-- Terminal descending rotations (`λ(e) ≤ M`) of a `OneSidedProcess` (`subsec:rdown`). -/
def OneSidedProcess.descendingTerminal {M : ℕ} {P : ℕ} (T : ScaleTree) (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  (proc.descendingRotations chain).filter (fun e =>
    let lam := rotLeftScale P chain e
    let rho := rotRightScale P chain e
    if lam ≤ M then
      let ν := lcaScaleTree T rho lam
      let c₂ := ((leafAddr T rho)[ν.length]?).getD 1
      let mPrev := mStart T (ν ++ [c₂]) - 1
      if hm : mPrev ≤ M then
        let hiShell := (blockAt (chain ⟨mPrev, Nat.lt_succ_of_le hm⟩) e.s).hi
        hiShell < e.z ∨ e.j = e.h ∨
          (proc.nextCascadeRot? e).elim true (fun eNext => decide (hiShell < eNext.y)) = true
      else False
    else False)

/-- Confined same-scale rotations of a `OneSidedProcess` (`z ∈ Z`). -/
def OneSidedProcess.sameScaleConfined {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  (proc.sameScaleRotations chain).filter (fun e =>
    let ℓ := rotRightScale P chain e
    if h : ℓ ≤ M then e.z ≤ (blockAt (chain ⟨ℓ, Nat.lt_succ_of_le h⟩) e.y).hi else False)

/-- Exiting same-scale rotations of a `OneSidedProcess` (`z > max Z`). -/
def OneSidedProcess.sameScaleExiting {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  (proc.sameScaleRotations chain).filter (fun e =>
    let ℓ := rotRightScale P chain e
    if h : ℓ ≤ M then (blockAt (chain ⟨ℓ, Nat.lt_succ_of_le h⟩) e.y).hi < e.z else False)

/-- Last key `s* = max(V_{L_p⁻} ∩ X_p)` present in `X_p` at the start of phase `p`. -/
def OneSidedProcess.sMax {P : ℕ} (proc : OneSidedProcess P) (Sp : IntervalBlock) : ℕ :=
  (keyFinset (proc.treeAt (proc.popStepIdx Sp.lo)) ∩ Sp.toFinset).sup id

/-- End of the core of phase `p`: `τ_empty(p) = popStepIdx(s*) + 1`. -/
def OneSidedProcess.tauEmpty {P : ℕ} (proc : OneSidedProcess P) (Sp : IntervalBlock) : ℕ :=
  proc.popStepIdx (proc.sMax Sp) + 1

/-- Core exits of a `OneSidedProcess`. -/
def OneSidedProcess.sameScaleCoreExit {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  (proc.sameScaleExiting chain).filter (fun e =>
    let ℓ := rotRightScale P chain e
    if h : ℓ ≤ M then e.stepIdx < proc.tauEmpty (blockAt (chain ⟨ℓ, Nat.lt_succ_of_le h⟩) e.s)
    else False)

/-- Late exits of a `OneSidedProcess`. -/
def OneSidedProcess.sameScaleLateExit {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) : Finset InternalPopRot :=
  (proc.sameScaleExiting chain).filter (fun e =>
    let ℓ := rotRightScale P chain e
    if h : ℓ ≤ M then proc.tauEmpty (blockAt (chain ⟨ℓ, Nat.lt_succ_of_le h⟩) e.s) ≤ e.stepIdx
    else False)

/-- Core exits of phase `p` of block `X` at scale `ℓ`. -/
def OneSidedProcess.phaseCoreExits {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p : ℕ) :
    Finset InternalPopRot :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ M then
    let subs := childSubblocks (chain ⟨ℓ, Nat.lt_succ_of_le h.2⟩) X
    let Sp := subblock1 subs p
    (proc.sameScaleCoreExit chain).filter (fun e =>
      rotRightScale P chain e = ℓ ∧ e.s ∈ Sp.toFinset)
  else ∅

/-- Lead blocks (1-indexed sub-block indices in `{p + 1, ..., K_X}`) of phase `p`. -/
def OneSidedProcess.leadBlocks {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p : ℕ) :
    Finset ℕ :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ M then
    let subs := childSubblocks (chain ⟨ℓ, Nat.lt_succ_of_le h.2⟩) X
    let vset := proc.phaseCoreExits chain ℓ X p
    (Finset.Icc (p + 1) subs.length).filter (fun b =>
      ∃ e ∈ vset, e.x ∈ (subblock1 subs b).toFinset)
  else ∅

/-- Lead exits of phase `p` of block `X` at scale `ℓ`. -/
def OneSidedProcess.leadExits {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p : ℕ) :
    Finset InternalPopRot :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ M then
    let subs := childSubblocks (chain ⟨ℓ, Nat.lt_succ_of_le h.2⟩) X
    let vset := proc.phaseCoreExits chain ℓ X p
    (proc.leadBlocks chain ℓ X p).biUnion (fun b =>
      let cands := vset.filter (fun e => e.x ∈ (subblock1 subs b).toFinset)
      cands.filter (fun e => ∀ e' ∈ cands,
        e.stepIdx < e'.stepIdx ∨ (e.stepIdx = e'.stepIdx ∧ e.j ≤ e'.j)))
  else ∅

/-- Trigger `POP` key of the unique lead exit promoting sub-block `c` in phase `p`. -/
def OneSidedProcess.leadPopKey {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p c : ℕ) : ℕ :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ M then
    let subs := childSubblocks (chain ⟨ℓ, Nat.lt_succ_of_le h.2⟩) X
    let nset := (proc.leadExits chain ℓ X p).filter
      (fun e => e.x ∈ (subblock1 subs c).toFinset)
    nset.sup InternalPopRot.s
  else 0

/-- Insertion-time Cartesian extension `H*_τ` of a `OneSidedProcess`. -/
def OneSidedProcess.cartesianExt {P : ℕ} (proc : OneSidedProcess P) (τ : ℕ) : BinaryTree ℕ :=
  let s₀ := ((proc.steps.take τ).filter (fun | .pop _ => true | _ => false)).length
  let tree := proc.treeAt τ
  let U := Finset.Icc (s₀ + 1) P \ keyFinset tree
  fillCartesianSlots proc.insStep U none none tree

/-- Interval-restricted Cartesian extension `B_p(τ)` of a `OneSidedProcess`. -/
noncomputable def OneSidedProcess.phaseBlockBST {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p τ : ℕ) :
    BinaryTree ℕ :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ M then
    let subs := childSubblocks (chain ⟨ℓ, Nat.lt_succ_of_le h.2⟩) X
    let Sp := subblock1 subs p
    restrictTree (proc.cartesianExt τ) {u : ℕ | Sp.hi < u ∧ u ≤ X.hi}
  else .nil

/-- Block-root summary BST `G_p(τ)` on `{p + 1, ..., K_X}` of a `OneSidedProcess`. -/
noncomputable def OneSidedProcess.phaseSummaryBST {M : ℕ} {P : ℕ} (proc : OneSidedProcess P)
    (chain : Fin (M + 1) → List IntervalBlock) (ℓ : ℕ) (X : IntervalBlock) (p τ : ℕ) :
    BinaryTree ℕ :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ M then
    let subs := childSubblocks (chain ⟨ℓ, Nat.lt_succ_of_le h.2⟩) X
    let Bp := proc.phaseBlockBST chain ℓ X p τ
    let remBlocks := subs.drop p
    (preorderSummaryBST Bp remBlocks 1).map (subblockIndex1 subs)
  else .nil


/-! ## 4. Section 6: Recursive Call Trace of `BuildScaleTree` (`obs:build-valid`) -/

/-- One recursive child call `(c', S')` reached by `buildScaleInternalLoop` inside
`buildScaleTreeAtQ (q' + 2) W S_in M_in`. -/
inductive BuildInternalLoopStep (q' W : ℕ) :
    ℕ → ℕ → List ℕ → ℕ → ℕ → Prop
  | here (S M c : ℕ) (cs : List ℕ) :
      BuildInternalLoopStep q' W S M (c :: cs) c S
  | next (S M c : ℕ) (cs : List ℕ) (child : ScaleTree) (S_next M_next c' S' : ℕ) :
      buildScaleTreeAtQ (q' + 1) (4 * c ^ 2 * W) S M = (some child, S_next, M_next) →
      BuildInternalLoopStep q' W S_next M_next cs c' S' →
      BuildInternalLoopStep q' W S M (c :: cs) c' S'

/-- Every recursive call `(addr, q, W, S_in)` spawned from the root call `Build(r, 1, P)`
(`obs:build-valid`: "The parameter `W` of every call is the weight of its node"). -/
inductive BuildCallTrace (r P : ℕ) : List ℕ → ℕ → ℕ → ℕ → Prop
  | root : BuildCallTrace r P [] r 1 P
  | child (addr : List ℕ) (q' W S_in M_in c S_c : ℕ) :
      BuildCallTrace r P addr (q' + 2) W S_in →
      BuildInternalLoopStep q' W S_in M_in
        (List.range' 1 (2 * alphaHierarchy (q' + 2) S_in)) c S_c →
      BuildCallTrace r P (addr ++ [c]) (q' + 1) (4 * c ^ 2 * W) S_c

end SplayTree
