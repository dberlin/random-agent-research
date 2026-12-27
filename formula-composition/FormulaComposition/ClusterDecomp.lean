module

public import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# Cluster Decomposition and 3-Piece Size-Cap Theorems

Machine-checked Lean 4.36 formalization of the tree-decomposition structural theorems:
1. Binary De Morgan formula trees (`Formula`, `RawFormula`), evaluation, leaf-size,
   and negation-to-leaves preservation (`RawFormula.eval_toNNF`, `RawFormula.leaves_toNNF`).
2. Monotone 1-hole contexts (`Context`) and the Monotone Context Decomposition
   `T(x; z) = T[0] ∨ (T[1] ∧ z)` (`monotone_context_decomp`).
3. Binary-Tree 1-Separator Theorem (`binary_tree_one_separator`): for any formula
   of leaf-size `L ≥ 2`, there is a subtree `A` with `L ≤ 3 * L(A) ≤ 2 * L`.
4. Exact 3-Piece Size-Cap Theorem (`exact_three_piece_size_cap`, `15aa8245` Ingredient 1):
   for any formula `Ψ` of leaf-size `L ≥ 3`,
   `Ψ = D[0] ∨ (C[0] ∧ P_3) ∨ (P_1 ∧ P_2 ∧ P_3)` with all 8 sharp size bounds.
   (Note: `L = 2` is impossible for `9 * L(P_1) ≤ 4 * L` with non-constant literals,
   so `L ≥ 3` is the exact threshold.)
5. Read-Once Cluster Decomposition Leaf Bound (`f398baaa` Step 1):
   LCA-closure bound `|B| ≤ 2|A| - 1` (`lca_closure_card_bound`),
   greedy path-chopping segment bound (`greedy_path_chop_bound`),
   and total read-once leaf bound `(M + 1)(s + 1) ≤ 10 L` (`read_once_cluster_leaf_bound`).
-/

namespace FormulaComposition

/-! ## 1. Binary De Morgan Formula Trees & Negation-to-Leaves Preservation -/

/-- Binary De Morgan formula in negation normal form (negations pushed to literals). -/
inductive Formula (α : Type) where
  | const (b : Bool) : Formula α
  | lit (v : α) (pos : Bool) : Formula α
  | and (l r : Formula α) : Formula α
  | or (l r : Formula α) : Formula α
  deriving Repr, DecidableEq

namespace Formula

/-- Evaluate a formula on a Boolean assignment. -/
def eval {α : Type} (x : α → Bool) : Formula α → Bool
  | const b => b
  | lit v pos => if pos then x v else !(x v)
  | and l r => eval x l && eval x r
  | or l r => eval x l || eval x r

/-- Leaf-size (number of variable literals; constants contribute 0). -/
def leaves {α : Type} : Formula α → ℕ
  | const _ => 0
  | lit _ _ => 1
  | and l r => leaves l + leaves r
  | or l r => leaves l + leaves r

/-- Push a top-level negation to the leaves via De Morgan's laws. -/
def neg {α : Type} : Formula α → Formula α
  | const b => const (!b)
  | lit v pos => lit v (!pos)
  | and l r => or (neg l) (neg r)
  | or l r => and (neg l) (neg r)

theorem eval_neg {α : Type} (x : α → Bool) : ∀ f : Formula α, (neg f).eval x = !(f.eval x)
  | const b => rfl
  | lit v pos => by cases pos <;> cases x v <;> simp [neg, eval]
  | and l r => by simp [neg, eval, eval_neg x l, eval_neg x r, Bool.not_and]
  | or l r => by simp [neg, eval, eval_neg x l, eval_neg x r, Bool.not_or]

theorem leaves_neg {α : Type} : ∀ f : Formula α, (neg f).leaves = f.leaves
  | const _ => rfl
  | lit _ _ => rfl
  | and l r => by simp [neg, leaves, leaves_neg l, leaves_neg r]
  | or l r => by simp [neg, leaves, leaves_neg l, leaves_neg r]

end Formula

/-- General De Morgan formula with arbitrary internal `not` gates. -/
inductive RawFormula (α : Type) where
  | const (b : Bool) : RawFormula α
  | var (v : α) : RawFormula α
  | not (f : RawFormula α) : RawFormula α
  | and (l r : RawFormula α) : RawFormula α
  | or (l r : RawFormula α) : RawFormula α
  deriving Repr, DecidableEq

namespace RawFormula

def eval {α : Type} (x : α → Bool) : RawFormula α → Bool
  | const b => b
  | var v => x v
  | not f => !(eval x f)
  | and l r => eval x l && eval x r
  | or l r => eval x l || eval x r

def leaves {α : Type} : RawFormula α → ℕ
  | const _ => 0
  | var _ => 1
  | not f => leaves f
  | and l r => leaves l + leaves r
  | or l r => leaves l + leaves r

def toNNF {α : Type} : RawFormula α → Formula α
  | const b => Formula.const b
  | var v => Formula.lit v true
  | not f => (toNNF f).neg
  | and l r => Formula.and (toNNF l) (toNNF r)
  | or l r => Formula.or (toNNF l) (toNNF r)

theorem eval_toNNF {α : Type} (x : α → Bool) : ∀ f : RawFormula α, (toNNF f).eval x = f.eval x
  | const _ => rfl
  | var _ => rfl
  | not f => by simp [toNNF, eval, Formula.eval_neg, eval_toNNF x f]
  | and l r => by simp [toNNF, eval, Formula.eval, eval_toNNF x l, eval_toNNF x r]
  | or l r => by simp [toNNF, eval, Formula.eval, eval_toNNF x l, eval_toNNF x r]

theorem leaves_toNNF {α : Type} : ∀ f : RawFormula α, (toNNF f).leaves = f.leaves
  | const _ => rfl
  | var _ => rfl
  | not f => by simp [toNNF, leaves, Formula.leaves_neg, leaves_toNNF f]
  | and l r => by simp [toNNF, leaves, Formula.leaves, leaves_toNNF l, leaves_toNNF r]
  | or l r => by simp [toNNF, leaves, Formula.leaves, leaves_toNNF l, leaves_toNNF r]

end RawFormula

/-! ## 2. Monotone 1-Hole Contexts & Decomposition -/

/-- A monotone 1-hole context in a binary De Morgan formula. -/
inductive Context (α : Type) where
  | hole : Context α
  | andL (c : Context α) (r : Formula α) : Context α
  | andR (l : Formula α) (c : Context α) : Context α
  | orL (c : Context α) (r : Formula α) : Context α
  | orR (l : Formula α) (c : Context α) : Context α
  deriving Repr, DecidableEq

namespace Context

/-- Plug a formula into the hole of a context. -/
def plug {α : Type} : Context α → Formula α → Formula α
  | hole, f => f
  | andL c r, f => Formula.and (plug c f) r
  | andR l c, f => Formula.and l (plug c f)
  | orL c r, f => Formula.or (plug c f) r
  | orR l c, f => Formula.or l (plug c f)

/-- Evaluate a context on assignment `x` with Boolean value `z` in the hole. -/
def evalCtx {α : Type} (x : α → Bool) : Context α → Bool → Bool
  | hole, z => z
  | andL c r, z => evalCtx x c z && r.eval x
  | andR l c, z => l.eval x && evalCtx x c z
  | orL c r, z => evalCtx x c z || r.eval x
  | orR l c, z => l.eval x || evalCtx x c z

/-- Number of variable leaves outside the hole. -/
def leavesCtx {α : Type} : Context α → ℕ
  | hole => 0
  | andL c r => leavesCtx c + r.leaves
  | andR l c => l.leaves + leavesCtx c
  | orL c r => leavesCtx c + r.leaves
  | orR l c => l.leaves + leavesCtx c

theorem eval_plug {α : Type} (x : α → Bool) (f : Formula α) :
    ∀ c : Context α, (c.plug f).eval x = c.evalCtx x (f.eval x)
  | hole => rfl
  | andL c r => by simp [plug, evalCtx, Formula.eval, eval_plug x f c]
  | andR l c => by simp [plug, evalCtx, Formula.eval, eval_plug x f c]
  | orL c r => by simp [plug, evalCtx, Formula.eval, eval_plug x f c]
  | orR l c => by simp [plug, evalCtx, Formula.eval, eval_plug x f c]

theorem leaves_plug {α : Type} (f : Formula α) :
    ∀ c : Context α, (c.plug f).leaves = c.leavesCtx + f.leaves
  | hole => by simp [plug, leavesCtx]
  | andL c r => by simp [plug, leavesCtx, Formula.leaves, leaves_plug f c]; omega
  | andR l c => by simp [plug, leavesCtx, Formula.leaves, leaves_plug f c]; omega
  | orL c r => by simp [plug, leavesCtx, Formula.leaves, leaves_plug f c]; omega
  | orR l c => by simp [plug, leavesCtx, Formula.leaves, leaves_plug f c]; omega

theorem leaves_plug_const {α : Type} (c : Context α) (b : Bool) :
    (c.plug (Formula.const b)).leaves = c.leavesCtx := by
  simp [leaves_plug, Formula.leaves]

/-- **Monotone Context Decomposition**: for any 1-hole monotone context `T`,
`T(x; z) = T[0] ∨ (T[1] ∧ z)` for all `z ∈ Bool`. -/
theorem monotone_context_decomp {α : Type} (x : α → Bool) (c : Context α) (z : Bool) :
    c.evalCtx x z = (c.evalCtx x false || (c.evalCtx x true && z)) := by
  induction c with
  | hole => cases z <;> rfl
  | andL c r ih =>
    simp only [evalCtx]
    rw [ih]
    cases c.evalCtx x false <;> cases c.evalCtx x true <;> cases r.eval x <;> cases z <;> rfl
  | andR l c ih =>
    simp only [evalCtx]
    rw [ih]
    cases l.eval x <;> cases c.evalCtx x false <;> cases c.evalCtx x true <;> cases z <;> rfl
  | orL c r ih =>
    simp only [evalCtx]
    rw [ih]
    cases c.evalCtx x false <;> cases c.evalCtx x true <;> cases r.eval x <;> cases z <;> rfl
  | orR l c ih =>
    simp only [evalCtx]
    rw [ih]
    cases l.eval x <;> cases c.evalCtx x false <;> cases c.evalCtx x true <;> cases z <;> rfl

/-- Formula-level form of the Monotone Context Decomposition:
`C[f] = C[0] ∨ (C[1] ∧ f)`. -/
theorem monotone_context_formula_decomp {α : Type} (x : α → Bool) (c : Context α) (f : Formula α) :
    (c.plug f).eval x =
      ((c.plug (Formula.const false)).eval x ||
        ((c.plug (Formula.const true)).eval x && f.eval x)) := by
  rw [eval_plug, eval_plug, eval_plug]
  exact monotone_context_decomp x c (f.eval x)

end Context

/-! ## 3. Binary-Tree 1-Separator Theorem -/

private theorem binary_tree_one_separator_aux {α : Type} :
    ∀ (u : Formula α) (L : ℕ), 2 ≤ L → 2 * L < 3 * u.leaves →
      ∃ (C : Context α) (A : Formula α),
        C.plug A = u ∧ L ≤ 3 * A.leaves ∧ 3 * A.leaves ≤ 2 * L
  | Formula.const _, L, hL, hgt => by simp [Formula.leaves] at hgt
  | Formula.lit _ _, L, hL, hgt => by simp [Formula.leaves] at hgt; omega
  | Formula.and l r, L, hL, hgt => by
    simp only [Formula.leaves] at hgt
    by_cases hlr : r.leaves ≤ l.leaves
    · by_cases hcap : 3 * l.leaves ≤ 2 * L
      · exact ⟨Context.andL Context.hole r, l, rfl, by omega, hcap⟩
      · obtain ⟨C', A, hplug, hlo, hhi⟩ := binary_tree_one_separator_aux l L hL (by omega)
        exact ⟨Context.andL C' r, A, by simp [Context.plug, hplug], hlo, hhi⟩
    · by_cases hcap : 3 * r.leaves ≤ 2 * L
      · exact ⟨Context.andR l Context.hole, r, rfl, by omega, hcap⟩
      · obtain ⟨C', A, hplug, hlo, hhi⟩ := binary_tree_one_separator_aux r L hL (by omega)
        exact ⟨Context.andR l C', A, by simp [Context.plug, hplug], hlo, hhi⟩
  | Formula.or l r, L, hL, hgt => by
    simp only [Formula.leaves] at hgt
    by_cases hlr : r.leaves ≤ l.leaves
    · by_cases hcap : 3 * l.leaves ≤ 2 * L
      · exact ⟨Context.orL Context.hole r, l, rfl, by omega, hcap⟩
      · obtain ⟨C', A, hplug, hlo, hhi⟩ := binary_tree_one_separator_aux l L hL (by omega)
        exact ⟨Context.orL C' r, A, by simp [Context.plug, hplug], hlo, hhi⟩
    · by_cases hcap : 3 * r.leaves ≤ 2 * L
      · exact ⟨Context.orR l Context.hole, r, rfl, by omega, hcap⟩
      · obtain ⟨C', A, hplug, hlo, hhi⟩ := binary_tree_one_separator_aux r L hL (by omega)
        exact ⟨Context.orR l C', A, by simp [Context.plug, hplug], hlo, hhi⟩

/-- **Binary-Tree 1-Separator Theorem**: For any formula `f` with `f.leaves ≥ 2`,
there exist a context `C` and subformula `A` such that `C.plug A = f` and
`L ≤ 3 * L(A) ≤ 2 * L` (equivalently `L/3 ≤ L(A) ≤ 2L/3`). -/
theorem binary_tree_one_separator {α : Type} (f : Formula α) (hf : 2 ≤ f.leaves) :
    ∃ (C : Context α) (A : Formula α),
      C.plug A = f ∧ f.leaves ≤ 3 * A.leaves ∧ 3 * A.leaves ≤ 2 * f.leaves :=
  binary_tree_one_separator_aux f f.leaves hf (by omega)

/-! ## 4. Exact 3-Piece Size-Cap Theorem (`15aa8245` Ingredient 1) -/

/-- **Exact 3-Piece Size-Cap Theorem**: For any formula `Ψ` with `L = Ψ.leaves ≥ 3`,
`Ψ` decomposes semantically as `D[0] ∨ (C[0] ∧ P_3) ∨ (P_1 ∧ P_2 ∧ P_3)` with
all 8 exact integer leaf-size caps. -/
theorem exact_three_piece_size_cap {α : Type} (Ψ : Formula α) (hΨ : 3 ≤ Ψ.leaves) :
    ∃ (D0 C0 P1 P2 P3 : Formula α),
      (∀ x, Ψ.eval x =
        (D0.eval x || (C0.eval x && P3.eval x) || (P1.eval x && P2.eval x && P3.eval x))) ∧
      3 * D0.leaves ≤ 2 * Ψ.leaves ∧
      9 * P1.leaves ≤ 4 * Ψ.leaves ∧
      9 * P2.leaves ≤ 4 * Ψ.leaves ∧
      2 * P3.leaves ≤ Ψ.leaves ∧
      3 * (P1.leaves + P2.leaves) ≤ 2 * Ψ.leaves ∧
      6 * (C0.leaves + P3.leaves) ≤ 5 * Ψ.leaves ∧
      6 * (P1.leaves + P3.leaves) ≤ 5 * Ψ.leaves ∧
      6 * (P2.leaves + P3.leaves) ≤ 5 * Ψ.leaves := by
  obtain ⟨D, B, hDB, hBlo, hBhi⟩ := binary_tree_one_separator Ψ (by omega)
  have hDsum : D.leavesCtx + B.leaves = Ψ.leaves := by
    rw [← Context.leaves_plug B D, hDB]
  let D0 := D.plug (Formula.const false)
  let D1 := D.plug (Formula.const true)
  have hD0L : D0.leaves = D.leavesCtx := Context.leaves_plug_const D false
  have hD1L : D1.leaves = D.leavesCtx := Context.leaves_plug_const D true
  -- Choose P3 to be the smaller of D1 and B, and Q to be the larger.
  have hsplit : ∃ (Q P3 : Formula α),
      (∀ x, Ψ.eval x = (D0.eval x || (Q.eval x && P3.eval x))) ∧
      Q.leaves + P3.leaves = Ψ.leaves ∧
      2 * P3.leaves ≤ Ψ.leaves ∧
      3 * Q.leaves ≤ 2 * Ψ.leaves ∧
      2 ≤ Q.leaves := by
    by_cases hcmp : D1.leaves ≤ B.leaves
    · refine ⟨B, D1, ?_, by omega, by omega, by omega, by omega⟩
      intro x
      have h := Context.monotone_context_formula_decomp x D B
      rw [hDB] at h
      rw [h]
      cases D0.eval x <;> cases D1.eval x <;> cases B.eval x <;> rfl
    · refine ⟨D1, B, ?_, by omega, by omega, by omega, by omega⟩
      intro x
      have h := Context.monotone_context_formula_decomp x D B
      rw [hDB] at h
      exact h
  obtain ⟨Q, P3, hQeval, hQsum, hP3cap, hQcap, hQge2⟩ := hsplit
  obtain ⟨C, P2, hCP2, hP2lo, hP2hi⟩ := binary_tree_one_separator Q hQge2
  have hCsum : C.leavesCtx + P2.leaves = Q.leaves := by
    rw [← Context.leaves_plug P2 C, hCP2]
  let C0 := C.plug (Formula.const false)
  let P1 := C.plug (Formula.const true)
  have hC0L : C0.leaves = C.leavesCtx := Context.leaves_plug_const C false
  have hP1L : P1.leaves = C.leavesCtx := Context.leaves_plug_const C true
  refine ⟨D0, C0, P1, P2, P3, ?_, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩
  intro x
  rw [hQeval x]
  have hC := Context.monotone_context_formula_decomp x C P2
  rw [hCP2] at hC
  rw [hC]
  cases D0.eval x <;> cases C0.eval x <;> cases P1.eval x <;> cases P2.eval x <;> cases P3.eval x <;> rfl

/-! ## 5. Read-Once Cluster Decomposition Leaf Bound (`f398baaa` Step 1) -/

/-- A rooted binary tree with Boolean marks on nodes, used to formalize LCA-closure. -/
inductive MarkedTree where
  | leaf (m : Bool) : MarkedTree
  | node (m : Bool) (l r : MarkedTree) : MarkedTree
  deriving Repr, DecidableEq

namespace MarkedTree

/-- Whether the subtree contains at least one marked node. -/
def hasMarked : MarkedTree → Bool
  | leaf m => m
  | node m l r => m || hasMarked l || hasMarked r

/-- Number of marked nodes `|A|` in the tree. -/
def countMarked : MarkedTree → ℕ
  | leaf m => if m then 1 else 0
  | node m l r => (if m then 1 else 0) + countMarked l + countMarked r

/-- Number of nodes in the LCA-closure `|B| = |LCA(A)|`.
A node is in `LCA(A)` iff it is marked or both its left and right subtrees contain marked nodes. -/
def countLCA : MarkedTree → ℕ
  | leaf m => if m then 1 else 0
  | node m l r =>
      (if m || (hasMarked l && hasMarked r) then 1 else 0) + countLCA l + countLCA r

theorem countMarked_eq_zero_of_not_hasMarked :
    ∀ t : MarkedTree, t.hasMarked = false → t.countMarked = 0
  | leaf false, _ => rfl
  | leaf true, h => by simp [hasMarked] at h
  | node false l r, h => by
    simp only [hasMarked, Bool.false_or, Bool.or_eq_false_iff] at h
    simp [countMarked, countMarked_eq_zero_of_not_hasMarked l h.1,
      countMarked_eq_zero_of_not_hasMarked r h.2]
  | node true _ _, h => by simp [hasMarked] at h

theorem countLCA_eq_zero_of_not_hasMarked :
    ∀ t : MarkedTree, t.hasMarked = false → t.countLCA = 0
  | leaf false, _ => rfl
  | leaf true, h => by simp [hasMarked] at h
  | node false l r, h => by
    simp only [hasMarked, Bool.false_or, Bool.or_eq_false_iff] at h
    simp [countLCA, h.1, h.2, countLCA_eq_zero_of_not_hasMarked l h.1,
      countLCA_eq_zero_of_not_hasMarked r h.2]
  | node true _ _, h => by simp [hasMarked] at h

/-- **LCA-Closure Size Bound**: If `A` is nonempty, `|LCA(A)| + 1 ≤ 2 |A|`. -/
theorem lca_closure_card_bound :
    ∀ t : MarkedTree, t.hasMarked = true → t.countLCA + 1 ≤ 2 * t.countMarked
  | leaf true, _ => by simp [countLCA, countMarked]
  | leaf false, h => by simp [hasMarked] at h
  | node m l r, h => by
    cases hl : l.hasMarked <;> cases hr : r.hasMarked
    · -- Neither child has marked nodes, so `m` must be true.
      have hm : m = true := by
        cases m with
        | true => rfl
        | false => simp [hasMarked, hl, hr] at h
      have hlm := countMarked_eq_zero_of_not_hasMarked l hl
      have hrm := countMarked_eq_zero_of_not_hasMarked r hr
      have hll := countLCA_eq_zero_of_not_hasMarked l hl
      have hrl := countLCA_eq_zero_of_not_hasMarked r hr
      simp [countLCA, countMarked, hm, hl, hr, hlm, hrm, hll, hrl]
    · -- Only `r` has marked nodes.
      have hlm := countMarked_eq_zero_of_not_hasMarked l hl
      have hll := countLCA_eq_zero_of_not_hasMarked l hl
      have ihr := lca_closure_card_bound r hr
      cases m <;> simp [countLCA, countMarked, hl, hr, hlm, hll] <;> omega
    · -- Only `l` has marked nodes.
      have hrm := countMarked_eq_zero_of_not_hasMarked r hr
      have hrl := countLCA_eq_zero_of_not_hasMarked r hr
      have ihl := lca_closure_card_bound l hl
      cases m <;> simp [countLCA, countMarked, hl, hr, hrm, hrl] <;> omega
    · -- Both `l` and `r` have marked nodes.
      have ihl := lca_closure_card_bound l hl
      have ihr := lca_closure_card_bound r hr
      cases m <;> simp [countLCA, countMarked, hl, hr] <;> omega

/-- Unconditional LCA-closure bound `|B| ≤ 2 |A|`. -/
theorem lca_closure_le_two_mul (t : MarkedTree) : t.countLCA ≤ 2 * t.countMarked := by
  cases h : t.hasMarked
  · rw [countLCA_eq_zero_of_not_hasMarked t h]; omega
  · have := lca_closure_card_bound t h; omega

end MarkedTree

/-! ### Greedy Path-Chopping Segment Bound -/

/-- Auxiliary greedy path-chopper: accumulates weights up to `s`, emitting maximal segments. -/
def greedyChopAux (s cur : ℕ) : List ℕ → List ℕ
  | [] => [cur]
  | w :: ws =>
    if cur + w ≤ s then greedyChopAux s (cur + w) ws
    else cur :: greedyChopAux s w ws

/-- Greedily chop a path's list of off-path subtree weights into maximal segments of sum `≤ s`. -/
def greedyChop (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | w :: ws => greedyChopAux s w ws

/-- Predicate: every pair of adjacent elements in a list has sum at least `bound`. -/
def AdjPairGe (bound : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => bound ≤ a + b ∧ AdjPairGe bound (b :: rest)

private theorem greedyChopAux_sum (s : ℕ) :
    ∀ (cur : ℕ) (ws : List ℕ), (greedyChopAux s cur ws).sum = cur + ws.sum
  | cur, [] => by simp [greedyChopAux]
  | cur, w :: ws => by
    unfold greedyChopAux
    split
    · rw [greedyChopAux_sum s (cur + w) ws]; simp; omega
    · simp [greedyChopAux_sum s w ws]

private theorem greedyChopAux_head_ge (s : ℕ) :
    ∀ (cur : ℕ) (ws : List ℕ), ∃ h tail, greedyChopAux s cur ws = h :: tail ∧ cur ≤ h
  | cur, [] => ⟨cur, [], rfl, Nat.le_refl _⟩
  | cur, w :: ws => by
    unfold greedyChopAux
    split
    · obtain ⟨h, tail, heq, hle⟩ := greedyChopAux_head_ge s (cur + w) ws
      exact ⟨h, tail, heq, by omega⟩
    · exact ⟨cur, greedyChopAux s w ws, rfl, Nat.le_refl _⟩

private theorem greedyChopAux_adjPairGe (s : ℕ) :
    ∀ (cur : ℕ) (ws : List ℕ), AdjPairGe (s + 1) (greedyChopAux s cur ws)
  | cur, [] => trivial
  | cur, w :: ws => by
    unfold greedyChopAux
    split
    · exact greedyChopAux_adjPairGe s (cur + w) ws
    · rename_i hgt
      have hrest := greedyChopAux_adjPairGe s w ws
      obtain ⟨h, tail, heq, hle⟩ := greedyChopAux_head_ge s w ws
      rw [heq] at hrest ⊢
      exact ⟨by omega, hrest⟩

private theorem adjPairGe_length_bound (bound : ℕ) :
    ∀ segs : List ℕ, AdjPairGe bound segs → (segs.length - 1) * bound ≤ 2 * segs.sum
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: [], ⟨hab, _⟩ => by simp; omega
  | a :: b :: c :: rest, ⟨hab, _, hrest⟩ => by
    have ih := adjPairGe_length_bound bound (c :: rest) hrest
    simp only [List.length_cons, List.sum_cons] at ih ⊢
    have h1 : (rest.length + 1 + 1 + 1 - 1) * bound =
        2 * bound + (rest.length + 1 - 1) * bound := by
      have : rest.length + 1 + 1 + 1 - 1 = 2 + (rest.length + 1 - 1) := by omega
      rw [this, Nat.add_mul]
    rw [h1]
    omega

/-- **Greedy Path-Chopping Segment Bound**: For any path `P` of off-path subtree weights,
the greedy partition into segments of weight `≤ s` produces `q_P = (greedyChop s P).length`
segments satisfying `(q_P - 1) * (s + 1) ≤ 2 * P.sum`. -/
theorem greedy_path_chop_bound (s : ℕ) (P : List ℕ) :
    ((greedyChop s P).length - 1) * (s + 1) ≤ 2 * P.sum := by
  cases P with
  | nil => simp [greedyChop]
  | cons w ws =>
    simp only [greedyChop]
    have hsum : (greedyChopAux s w ws).sum = (w :: ws).sum := by
      rw [greedyChopAux_sum]; simp
    rw [← hsum]
    exact adjPairGe_length_bound (s + 1) _ (greedyChopAux_adjPairGe s w ws)

/-- Sum of segment counts across a list of compressed paths. -/
theorem greedy_paths_total_segments_bound (s : ℕ) :
    ∀ paths : List (List ℕ),
      (paths.map (fun P => (greedyChop s P).length)).sum * (s + 1) ≤
        paths.length * (s + 1) + 2 * (paths.map List.sum).sum
  | [] => by simp
  | P :: rest => by
    have ih := greedy_paths_total_segments_bound s rest
    have hP := greedy_path_chop_bound s P
    have hlen : (greedyChop s P).length * (s + 1) ≤ (s + 1) + 2 * P.sum := by
      cases hq : (greedyChop s P).length with
      | zero => simp
      | succ k =>
        rw [hq, Nat.add_sub_cancel] at hP
        have : (k + 1) * (s + 1) = (s + 1) + k * (s + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [this]
        omega
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

/-- **Read-Once Cluster Decomposition Leaf Bound (`f398baaa` Step 1, exact `B = LCA(A) ∪ {root}` counts)**:
With `B = LCA(A) ∪ {root}` having `|B| = b ≤ 2a` (`a ≥ 1`), at most `b - 1` compressed paths
(`paths.length + 1 ≤ b`) of total off-path leaf weight `≤ L`, and skeleton leaf-size
`M ≤ b + 1 + 2 ∑ q_P`, greedy path-chopping yields `(M + 1)(s + 1) ≤ 10 L`
(matching `3b + 4L/(s+1) ≤ 6a + 4L/(s+1) ≤ 10L/(s+1)`). -/
theorem read_once_cluster_leaf_bound
    (L s a b M : ℕ) (paths : List (List ℕ))
    (ha : a * (s + 1) ≤ L)
    (hb : b ≤ 2 * a)
    (hp : paths.length + 1 ≤ b)
    (hW : (paths.map List.sum).sum ≤ L)
    (hM : M ≤ b + 1 + 2 * (paths.map (fun P => (greedyChop s P).length)).sum) :
    (M + 1) * (s + 1) ≤ 10 * L := by
  have hseg := greedy_paths_total_segments_bound s paths
  have hp_mul : (paths.length + 1) * (s + 1) ≤ b * (s + 1) := Nat.mul_le_mul_right (s + 1) hp
  have hb_mul : b * (s + 1) ≤ (2 * a) * (s + 1) := Nat.mul_le_mul_right (s + 1) hb
  have hM_mul : (M + 1) * (s + 1) ≤
      (b + 2 + 2 * (paths.map (fun P => (greedyChop s P).length)).sum) * (s + 1) :=
    Nat.mul_le_mul_right (s + 1) (by omega)
  have h1 : (b + 2 + 2 * (paths.map (fun P => (greedyChop s P).length)).sum) * (s + 1) =
      b * (s + 1) + 2 * (s + 1) + 2 * ((paths.map (fun P => (greedyChop s P).length)).sum * (s + 1)) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  have h2 : (2 * a) * (s + 1) = 2 * (a * (s + 1)) := Nat.mul_assoc 2 a (s + 1)
  have h3 : (paths.length + 1) * (s + 1) = paths.length * (s + 1) + (s + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

end FormulaComposition
