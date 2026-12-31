module

public import NumericUnpair
public import NumericTables

@[expose] public section
noncomputable section
namespace Multi.Hard.Numeric
open Filter Multi.TM Multi.Hard.LogRows Multi.ParityEdges
open scoped Classical

def tableWord (R : List Bool → List Bool) (x : List Bool) := (unpair (R x)).1

def budgetWord (R : List Bool → List Bool) (x : List Bool) := (unpair (R x)).2

theorem split_printer {R : List Bool → List Bool} (h : Prints R) :
    Prints (tableWord R) ∧ Prints (budgetWord R) := by
  have input : C List.length (fun x : List Bool => [x]) id := C.pick 0 (fun _ => rfl) (Bound.input _)
  obtain ⟨left,right⟩ := projections (Multi.Hard.compose h input)
  exact ⟨Multi.TM.prints left,Multi.TM.prints right⟩

/-- One reduction printer on the actual labelled graph. The side lengths
    are not supplied: `unpair` consumes the table header and takes the rest
    of the output as a little-endian binary budget. -/
theorem joint_no_list {u p : ℕ → ℕ} {K : ℕ} {ε : ℝ} (out : Tables u) (R : List Bool → List Bool)
    (hc : 2 ≤ K) (small : Narrow K u) (good : Correct out (budgetWord R)) (printer : Prints R)
    (framed : ∀ᶠ j in atTop, ∀ x, ∃ w, R (adjacency j x) = pair (scalarBits (u j) (out j x)) w)
    (he : 0 < ε) (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (bits : ∀ᶠ j in atTop, Short (budgetWord R) K j ∧ BudgetQueries (budgetWord R) K j)
    (rows : ∀ᶠ j in atTop, ∀ b X, Literal.Computes (dyadic j).b (p j)
      (fun x => decide (out j x b X))) :
    HardInE ∧ ∃ F, Prints F ∧ ∀ᶠ j in atTop,
      (∀ x : List Bool, x.length = (dyadic j).n →
        F x = scalarBits (u j) (out j (chooseOdd (budgetWord R) K j))) ∧
      parity (chooseOdd (budgetWord R) K j) = true ∧
      ¬Fits {out j (chooseOdd (budgetWord R) K j)} ⌊((dyadic j).n:ℝ)^((rate ε/2)/2)⌋₊ := by
  obtain ⟨ht,hb⟩ := split_printer printer
  have one : Uniform out := by
    refine ⟨tableWord R,ht,?_⟩
    filter_upwards [framed] with j h
    intro x
    obtain ⟨w,hw⟩ := h x
    rw [tableWord,hw,unpair_pair]
  exact ⟨no_list_E out _ hc small good one hb he table bits rows,
    no_list_tables out _ hc small good one hb he table bits rows⟩

end Multi.Hard.Numeric
