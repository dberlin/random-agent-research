module

public import LiteralTrees
public import LogPadding

@[expose] public section
noncomputable section
namespace Multi.Literal
open Multi.ParityEdges Multi.QueryTail Multi.LadderConsequences Multi.DepthLadder Classical

variable {b p u v : ℕ}

/-- Combine ordinary table rows and arbitrary budget rows at *unchanged*
    depth. The same bit ordering is used as in the joint counting argument. -/
theorem encode (hu : 1 ≤ u) (out : Cube b → Answer u v)
    (table : ∀ g X, ∃ t : QueryTree b p, ∀ x, evalTree t x = decide ((out x).1 g X))
    (bits : ∀ i, ∃ t : QueryTree b p, ∀ x, evalTree t x = (out x).2 i) :
    ∃ ts : List (QueryTree b p), ∀ x,
      ts.map (fun t => evalTree t x) = encodeScalarOutput hu v (out x) := by
  choose t ht using table
  choose r hr using bits
  let e := (Fintype.equivFinOfCardEq (card_row_eq u hu)).symm
  refine ⟨List.ofFn (fun i => t (e i).1 (e i).2) ++ List.ofFn r,fun x => ?_⟩
  simp only [List.map_append,List.map_ofFn,Function.comp_def,ht,hr,e,encodeScalarOutput]

end Multi.Literal

namespace Multi.Hard.Literals
open Filter Multi.ParityEdges Multi.QueryTail Multi.LadderConsequences Multi.Hard.LogRows Classical

variable {u p q : ℕ → ℕ} {C : ℕ} (out : Tables u) (bs : BudgetForest q)

def Rows (p : ℕ → ℕ) : Prop := ∀ᶠ j in atTop, ∀ g X, ∃ t : QueryTree (dyadic j).b (p j),
  ∀ x, evalTree t x = decide (out j x g X)

theorem of_tests (h : ∀ᶠ j in atTop, ∀ g X, Literal.Computes (dyadic j).b (p j)
    (fun x => decide (out j x g X))) : Rows out p :=
  h.mono fun _ h g X => (h g X).tree

theorem of_edges (h : AdaptiveRows out p) : Rows out p := by
  filter_upwards [h] with j hj
  intro g X
  obtain ⟨t,eq⟩ := hj g X
  exact ⟨TwistedLadder.compileEdgeORTree _ t,fun x =>
    (TwistedLadder.evalTree_compileEdgeORTree _ t x).trans (eq x)⟩

theorem ordered (small : Narrow C u) (rows : Rows out p) :
    ∀ᶠ j in atTop, ∃ (hu : 1 ≤ u j) (ts : List (QueryTree (dyadic j).b (p j))), ∀ x,
      ts.map (fun q => evalTree q x) = encodeScalarOutput hu 0 (answer out j x) := by
  filter_upwards [small,rows] with j bound tests
  exact ⟨bound.1,Literal.encode bound.1 (answer out j) tests (fun i => Fin.elim0 i)⟩

theorem paired (small : Narrow C u) (rows : Rows out p) :
    ∀ᶠ j in atTop, ∃ (hu : 1 ≤ u j) (ts : List (QueryTree (dyadic j).b (max (p j) (q j)))),
      ∀ x, ts.map (fun t => evalTree t x) = encodeScalarOutput hu (bs j).length (pairRows out bs j x) := by
  filter_upwards [ordered out small rows] with j trees
  obtain ⟨hu,tt,values⟩ := trees
  obtain ⟨tables,table⟩ := pad_list tt (le_max_left _ (q j))
  obtain ⟨budgets,bits⟩ := pad_list (bs j) (le_max_right (p j) _)
  refine ⟨hu,tables ++ budgets,fun x => ?_⟩
  rw [List.map_append,table,bits,output_compileTree,values]
  change encodeScalarOutput hu 0 (answer out j x) ++ budgetBits bs j x = _
  rw [← printed_budget out bs]
  unfold encodeScalarOutput
  rw [List.ofFn_zero,List.append_nil]
  apply congrArg (fun ys : List Bool => ys ++ List.ofFn (pairRows out bs j x).2)
  apply congrArg (List.ofFn (n := 2 ^ u j))
  funext i
  apply decide_eq_decide.mpr
  exact Iff.rfl

end Multi.Hard.Literals
