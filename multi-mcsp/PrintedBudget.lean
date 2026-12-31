module
public import PrintedPair
public import LiteralVariable

@[expose] public section
noncomputable section
namespace Multi.Hard.Printed
open Classical Filter Multi.ParityEdges Multi.TM Multi.QueryTail
open Multi.Hard.Numeric (tableWord budgetWord)

/-- The same integer is used to judge the output whether or not the
printer omitted leading zeroes from its little-endian budget. -/
theorem price_eq {b q : ℕ} (bs : List (QueryTree b q)) (x : Cube b) (w : List Bool)
    (len : w.length ≤ bs.length) (agree : ∀ i : Fin bs.length,
      evalTree (bs.get i) x = w[i.val]?.getD false) :
    rank (output (bs.map compileTree) x) = rank w := by
  rw [output_compileTree]
  have eq : bs.map (fun t => evalTree t x) = List.ofFn fun i : Fin bs.length => w[i.val]?.getD false := by
    calc
      _ = (List.ofFn bs.get).map (fun t => evalTree t x) := by rw [List.ofFn_get]
      _ = _ := by rw [List.map_ofFn]; exact congrArg List.ofFn (funext agree)
  exact (congrArg rank eq).trans (Numeric.pad_rank w len)

variable {u p q : ℕ → ℕ} {K : ℕ} {ε : ℝ}
  (R : List Bool → List Bool) (machine : Prints R) (cap : 2 ≤ K) (small : Narrow K u)
  (format : ∀ᶠ j in atTop, Frame R u K j) (correct : Solves R u) (he : 0 < ε)
  (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
  (rows : ∀ᶠ j in atTop, ∀ i : Fin (2^u j), ∃ test : Cube (cells j) → Bool,
    Literal.Computes (cells j) (p j) test ∧ AtCell j i.val (tableWord R) test)

include machine cap small format correct he table rows

/-- General adaptive budget depths. The additional printer for legal
paths must expose the actual query literals, but never any table-row tree. -/
theorem paths (bs : BudgetForest q) (effective : Literals.LegalPaths bs)
    (depth : ∀ᶠ j in atTop, q j ≤ p j)
    (width : ∀ᶠ j in atTop, (bs j).length ≤ K*(j+3))
    (bits : ∀ᶠ j in atTop, ∀ x, let w := budgetWord R (adjacency j x);
      w.length ≤ (bs j).length ∧ ∀ i : Fin (bs j).length, evalTree ((bs j).get i) x = w[i.val]?.getD false) :
    HardInE := by
  have good : ExactVariable (tables u (tableWord R)) bs (fun _ => rank) := by
    filter_upwards [correct,bits] with j ok read
    intro x
    rw [price_eq (bs j) x _ (read x).1 (read x).2]
    exact ok x
  have one : Uniform (tables u (tableWord R)) :=
    ⟨_,(Numeric.split_printer machine).1,(split_frame small format).mono fun _ h => h.2.1⟩
  exact Literals.variable_E _ bs (fun _ => rank) cap small good one effective he table depth width
    (adaptive_rows small rows)

/-- For logarithmically many queries per budget bit, even the legal-path
printer is unnecessary. The witnesses for different bits are unrelated. -/
theorem logarithmic
    (bits : ∀ᶠ j in atTop, ∀ i : Fin (Numeric.width K j), ∃ test : Cube (cells j) → Bool,
      Literal.Computes (cells j) (Numeric.width K j) test ∧ AtCell j i.val (budgetWord R) test) :
    HardInE := by
  have split := split_frame small format
  have short : ∀ᶠ j in atTop, Numeric.Short (budgetWord R) K j ∧ Numeric.BudgetQueries (budgetWord R) K j := by
    filter_upwards [split,bits] with j ok read
    exact ⟨ok.1,budget_queries read⟩
  have good : Numeric.Correct (tables u (tableWord R)) (budgetWord R) := correct
  exact (Numeric.joint_no_list _ R cap small good machine (split.mono fun _ h => h.2.2)
    he table short (table_queries small rows)).1

end Multi.Hard.Printed
