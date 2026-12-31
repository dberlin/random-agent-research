module

public import GcostMainPoly
public import Guard7List

@[expose] public section

/-!
# The clocked patched answers

The substituted top comparisons of Theorem 7's panel read, for each row, either
the term's own assignment or the residual answer table. This file clocks that
read: all rows pay for membership and an assignment lookup; the others add a scan of the
residual polynomial. The result is exactly `Guard7.gpatchBits` applied to the
explicit residual tables `Guard7.ansX`, so it is the Boolean oracle that the
clocked panel executor consumes.
-/

namespace ThresholdCounting.Gcost
open Finset Counted Polynomial ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel

section Patch
variable {ι D : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
variable {L E : ι → D → ℚ} {θ : ι → ℚ}

/-- The clocked patched answer of one row at one point. -/
noncomputable def cpatch (L : ι → D → ℚ) (z : Term (realRows L))
    (offsets : ↥z.1.val → ℚ) (st : State ι D) (off : ℚ) (i : ι) : Counted Bool := do
  tick (2 * Fintype.card ι + 1)
  if h : i ∈ z.1.val then pure (z.2 ⟨i, h⟩)
  else cans L z.1 offsets st off i

/-- The clocked patched answer is the explicit patched answer. -/
theorem cpatch_val (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val)
    (x : D → Bool) (i : ι) :
    (cpatch L z (keyOff L E θ z.1 a) (gsolve L z.1.val.toList).val
      (offQ E θ (extendBits (rowSupport (realRows E) i) (restrictBits (rowSupport (realRows E) i) x)) i) i).val
      = gpatchBits (ansX L E θ) z a x i := by
  rw [cpatch, Counted.bind_val, gpatchBits, gpatchTable]
  by_cases h : i ∈ z.1.val
  · simp [h]
  · simp only [h, ↓reduceDIte]
    exact cans_ansX z.1 a i _

/-- A charge for one clocked patched answer. -/
def patchCost (g G W m dc : ℕ) : ℕ :=
  2*m + 1 + (answerReads m dc + ((m + 1) * (m * (m * (chg G W + chg G W + 1) + chg G W
      + (dc * (chg G W + chg G W) + chg G W) + chg G W) + (chg G W + chg G W))
    + (m + 1) * (2 * (4 * ansBits g m dc + 5) ^ 2)))

theorem one_le_patchCost (g G W m dc : ℕ) : 1 ≤ patchCost g G W m dc := by
  rw [patchCost]; omega

variable {g : ℕ}

theorem cpatch_cost {G W : ℕ} (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val)
    (st : State ι D) (x : D → Bool) (i : ι)
    (hst : ∀ p q : ι, Fits (st.2 p q) g) (hL : ∀ p q, Fits (L p q) g)
    (hoff : ∀ (y : D → Bool) (q : ι), Fits (offQ E θ y q) g)
    (h2g : 2 * g ≤ G) (hcf : (2 * g + 1) * Fintype.card ι ≤ G)
    (hB1 : (2 * g + 1) * Fintype.card ι + (2 * g + 1) * Fintype.card D ≤ G)
    (hB : ansBits g (Fintype.card ι) (Fintype.card D) ≤ G)
    (hw : Fintype.card ι ≤ W) (hwd : Fintype.card D ≤ W) :
    (cpatch L z (keyOff L E θ z.1 a) st
      (offQ E θ (extendBits (rowSupport (realRows E) i) (restrictBits (rowSupport (realRows E) i) x)) i) i).cost
      ≤ patchCost g G W (Fintype.card ι) (Fintype.card D) := by
  rw [cpatch, patchCost]
  refine bind_add_le _ _ le_rfl ?_
  by_cases h : i ∈ z.1.val
  · simp [h]
  · simp only [h, ↓reduceDIte]
    exact cans_cost z.1 a st _ i (fun p => hoff _ p.val) hst hL (hoff _ i)
      h2g hcf hB1 hB hw hwd

end Patch

end ThresholdCounting.Gcost
