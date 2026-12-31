module

public import ForcedLower
public import HardAddress

@[expose] public section
noncomputable section
namespace Multi.Hard.LogRows
open Filter Multi.ParityEdges Multi.QueryTail Multi.LadderConsequences Multi.TwistedLadder

variable {b p q : ℕ}

/-- Extra levels ask a constant query. This padding is used only in the
    counting proof and does not give the machine a depth schedule. -/
theorem pad (t : QueryTree b p) (h : p ≤ q) :
    ∃ u : QueryTree b q, ∀ x, evalTree u x = evalTree t x := by
  induction q, h using Nat.le_induction with
  | base => exact ⟨t,fun _ => rfl⟩
  | succ q _ ih =>
    obtain ⟨u,eq⟩ := ih
    exact ⟨.branch (.stop false) (fun _ => u),eq⟩

theorem pad_list (ts : List (QueryTree b p)) (h : p ≤ q) :
    ∃ us : List (QueryTree b q), ∀ x, us.map (fun t => evalTree t x) = output (ts.map compileTree) x := by
  choose extend eq using fun t : QueryTree b p => pad t h
  refine ⟨ts.map extend,fun x => ?_⟩
  simp only [List.map_map,output_compileTree,Function.comp_def,eq]

variable {u depth budget : ℕ → ℕ} {C : ℕ} (out : Tables u) (bs : BudgetForest budget)

def budgetBits (j : ℕ) (x : Cube (dyadic j).b) := output ((bs j).map compileTree) x

def price (j : ℕ) (x : Cube (dyadic j).b) := rank (budgetBits bs j x)

def pairRows (j : ℕ) (x : Cube (dyadic j).b) : DepthLadder.Answer (u j) (bs j).length :=
  (out j x,fun i => evalTree ((bs j).get i) x)

theorem printed_budget (j : ℕ) (x : Cube (dyadic j).b) :
    List.ofFn (pairRows out bs j x).2 = budgetBits bs j x := by
  rw [budgetBits,output_compileTree]
  exact List.ext_getElem (by simp) (fun i _ _ => by simp [pairRows])

theorem paired_trees (small : Narrow C u) (rows : AdaptiveRows out depth) :
    ∀ᶠ j in atTop, ∃ (hu : 1 ≤ u j) (ts : List (QueryTree (dyadic j).b (max (depth j) (budget j)))),
      ∀ x, ts.map (fun t => evalTree t x) = encodeScalarOutput hu (bs j).length (pairRows out bs j x) := by
  filter_upwards [reindex_adaptive out small rows] with j trees
  obtain ⟨hu,tt,values⟩ := trees
  obtain ⟨tables,table⟩ := pad_list (tt.map (compileEdgeORTree (dyadic j))) (le_max_left _ (budget j))
  obtain ⟨budgets,bits⟩ := pad_list (bs j) (le_max_right (depth j) _)
  refine ⟨hu,tables ++ budgets,fun x => ?_⟩
  rw [List.map_append,table,bits,output_compileTree,List.map_map]
  simp only [Function.comp_def,evalTree_compileEdgeORTree,values]
  change encodeScalarOutput hu 0 (answer out j x) ++ budgetBits bs j x = _
  rw [← printed_budget out bs]
  unfold encodeScalarOutput
  rw [List.ofFn_zero,List.append_nil]
  apply congrArg (fun ys : List Bool => ys ++ List.ofFn (pairRows out bs j x).2)
  apply congrArg (List.ofFn (n := 2 ^ u j))
  funext i
  apply decide_eq_decide.mpr
  exact Iff.rfl

end Multi.Hard.LogRows
