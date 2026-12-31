module

public import DenseHCPortfolioGates

@[expose] public section

namespace DenseHC.Factor
open Circuit Finset
open scoped Classical

variable {α : ℝ}

/-- Theorem 1. One full-matrix binary circuit per order, with no input for
D or R. The finite initial segment uses paid truth tables. Uniformity of the
coefficient in n includes the cost of constants in the original Steps model. -/
theorem hidden_quadratic (lp35 : LPY35) (lp42 : LPY42) (ha : 0 < α) :
    ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → Hidden α false n (C * n^2) := by
  obtain ⟨d⟩ := design lp42 ha
  obtain ⟨C,N,large⟩ := d.decision lp35
  let tiny := ∑ n ∈ range N, tableCost (MatrixBit n)
  refine ⟨C + tiny + 2,?_⟩
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  have np : 1 ≤ n^2 := by simpa using Nat.pow_le_pow_left (show 1 ≤ n by omega) 2
  obtain ⟨S,s,ready⟩ := seed (MatrixBit n)
  have inputs : Matrix S (graphOf (V := Fin n)) := fun i j => (input (i,j)).save s
  by_cases big : N ≤ n
  · obtain ⟨T,w,t,out,ok⟩ := large n big ready inputs
    unfold Hidden
    refine promise (s.join t ?_) out (fun x h => ok x h.1 h.2)
    linarith only [np,Nat.zero_le (tiny * n^2)]
  · obtain ⟨T,t,out⟩ := table ready (fun x : MatrixBit n → Bool => x)
      (fun i => (input i).save s) (fun x => Hamiltonian (graphOf x))
    have bound : tableCost (MatrixBit n) ≤ tiny :=
      single_le_sum (f := fun i => tableCost (MatrixBit i)) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (lt_of_not_ge big))
    unfold Hidden
    refine promise (s.join t ?_) out (fun _ _ => Iff.rfl)
    exact (show 2 + tableCost (MatrixBit n) ≤ C + tiny + 2 by omega).trans
      (Nat.le_mul_of_pos_right _ np)

/-- Explicit G-only promise. The same circuit handles every valid witness
simultaneously, including when the graph itself is irregular. -/
theorem graph_only (lp35 : LPY35) (lp42 : LPY42) (ha : 0 < α) :
    ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n →
      PromiseCircuit (fun x : MatrixBit n → Bool => Legal false (graphOf x) ∧ HasFactor α (graphOf x))
        (fun x => Hamiltonian (graphOf x)) (C*n^2) := hidden_quadratic lp35 lp42 ha

/-- Both modes and both actual encodings. Projection of a supplied graph
onto its first sheet is charged; the second sheet need never be inspected. -/
theorem quadratic_encodings (lp35 : LPY35) (lp42 : LPY42) (ha : 0 < α) :
    ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ u : Bool,
      Hidden α u n (C*n^2) ∧ PackedHidden α u n (C*n^2 + 1) ∧
      OneMatrix α u n (C*n^2) ∧ OnePacked α u n (C*n^2 + 1) ∧
      TwoMatrix α n (C*n^2 + 1) ∧ TwoPacked α u n (C*n^2 + 2) := by
  obtain ⟨C,all⟩ := hidden_quadratic lp35 lp42 ha
  exact ⟨C,fun n hn => (all n hn).encodings (by omega)⟩

end DenseHC.Factor
