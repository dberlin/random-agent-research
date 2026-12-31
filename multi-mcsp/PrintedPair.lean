module
public import PrintedRows
public import NumericJoint

@[expose] public section
noncomputable section
namespace Multi.Hard.Printed
open Classical Filter Multi.TwistedLadder Multi.ParityEdges Multi.ReductionRows Multi.TM
open Multi.Hard.Numeric (tableWord budgetWord)

/-- One tape: unary table length, separator, table, then the binary
budget. Only the table length must be fixed at a given graph size. -/
def Frame (R : List Bool → List Bool) (u : ℕ → ℕ) (K j : ℕ) := ∀ x,
  ∃ a b : List Bool, R (adjacency j x) = pair a b ∧ a.length = 2^(u j) ∧ b.length ≤ K*(j+3)

def Solves (R : List Bool → List Bool) (u : ℕ → ℕ) := ∀ᶠ j in atTop, ∀ x,
  Fits {decode (u j) (tableWord R (adjacency j x))} (rank (budgetWord R (adjacency j x))) ↔
    ∃ S, IsVertexCover (dyadic j) x S ∧ S.card ≤ (dyadic j).n / 2

variable {R : List Bool → List Bool} {u p : ℕ → ℕ} {K : ℕ}

theorem split_frame (small : Narrow K u) (format : ∀ᶠ j in atTop, Frame R u K j) :
    ∀ᶠ j in atTop, Numeric.Short (budgetWord R) K j ∧
      (∀ x, tableWord R (adjacency j x) = scalarBits (u j) (tables u (tableWord R) j x)) ∧
      ∀ x, ∃ w, R (adjacency j x) = pair (scalarBits (u j) (tables u (tableWord R) j x)) w := by
  filter_upwards [small,format] with j h valid
  have parsed (x) : R (adjacency j x) = pair (tableWord R (adjacency j x)) (budgetWord R (adjacency j x)) ∧
      (tableWord R (adjacency j x)).length = 2^(u j) ∧ (budgetWord R (adjacency j x)).length ≤ K*(j+3) := by
    obtain ⟨a,b,eq,len,cap⟩ := valid x
    simp only [tableWord,budgetWord,eq,unpair_pair]
    exact ⟨True.intro,len,cap⟩
  have agree (x) : tableWord R (adjacency j x) = scalarBits (u j) (tables u (tableWord R) j x) :=
    (encode_decode h.1 _ (parsed x).2.1).symm
  exact ⟨fun x => (parsed x).2.2,agree,fun x => ⟨_,(parsed x).1.trans
    (congrArg (fun a => pair a (budgetWord R (adjacency j x))) (agree x))⟩⟩

/-- No budget tree is given. In particular, the high bits above the
printer's variable length denote zero and may have different witnesses. -/
theorem budget_queries {j : ℕ}
    (rows : ∀ i : Fin (Numeric.width K j), ∃ test : Cube (cells j) → Bool,
      Literal.Computes (cells j) (Numeric.width K j) test ∧ AtCell j i.val (budgetWord R) test) :
    Numeric.BudgetQueries (budgetWord R) K j := by
  intro i
  obtain ⟨test,ok,read⟩ := rows i
  exact ReductionRows.restrict _ _ ok read.read

theorem table_queries (small : Narrow K u)
    (rows : ∀ᶠ j in atTop, ∀ i : Fin (2^u j), ∃ test : Cube (cells j) → Bool,
      Literal.Computes (cells j) (p j) test ∧ AtCell j i.val (tableWord R) test) :
    ∀ᶠ j in atTop, ∀ g X, Literal.Computes (dyadic j).b (p j)
      (fun x => decide (tables u (tableWord R) j x g X)) := by
  filter_upwards [small,rows] with j h tests
  intro g X
  let i := rowIndex h.1 (g,X)
  obtain ⟨test,ok,read⟩ := tests i
  have eq : (fun x => (tableWord R (adjacency j x))[i.val]?.getD false) =
      fun x => decide (tables u (tableWord R) j x g X) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    rfl
  rw [← eq]
  exact ReductionRows.restrict _ _ ok read.read

end Multi.Hard.Printed
