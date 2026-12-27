module

public import Thm6_Core

/-!
# Theorem 6: bookkeeping for the linear layers

Pair sums factor: for the sum `λ` of a uniform row of each of the two maps,
`E (-1)^(λ(x))` is the product of the two row averages (`Net.pairSum_eq`), so
a bound on either average bounds the pair sum (`Net.pairSum_le_left`,
`Net.pairSum_le_right`). The weight of a concatenation of coefficient lists
adds (`Net.coefWeight_append`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset

noncomputable section

namespace Thm6

variable {b B : ℕ}

namespace Net

variable (N : Net b B)

/-- The sum over the rows of a list of the sign of the row at `x`. -/
def rowSum (rows : List ℕ) (x : Fin B → Word b) : ℝ :=
  (rows.map fun p => tableSign (N.val (zeroTable, x) 3 p)).sum

theorem pairSum_eq (rows1 rows2 : List ℕ) (x : Fin B → Word b) :
    N.pairSum rows1 rows2 x = N.rowSum rows1 x * N.rowSum rows2 x := by
  unfold pairSum rowSum
  rw [← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun q _ => tableSign_xor _ _

theorem abs_rowSum_le (rows : List ℕ) (x : Fin B → Word b) :
    |N.rowSum rows x| ≤ rows.length := by
  unfold rowSum
  induction rows with
  | nil => simp
  | cons p rows ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 : |tableSign (N.val (zeroTable, x) 3 p)| ≤ 1 := by
      unfold tableSign
      split_ifs <;> norm_num
    calc |tableSign (N.val (zeroTable, x) 3 p) +
          (rows.map fun p => tableSign (N.val (zeroTable, x) 3 p)).sum|
        ≤ |tableSign (N.val (zeroTable, x) 3 p)| +
          |(rows.map fun p => tableSign (N.val (zeroTable, x) 3 p)).sum| := abs_add_le _ _
      _ ≤ 1 + rows.length := add_le_add h1 ih
      _ = (rows.length : ℝ) + 1 := add_comm _ _

theorem pairSum_le_left (rows1 rows2 : List ℕ) (x : Fin B → Word b) {ε : ℝ}
    (h : |N.rowSum rows1 x| ≤ ε * rows1.length) :
    |N.pairSum rows1 rows2 x| ≤ ε * (rows1.length * rows2.length) := by
  rw [pairSum_eq, abs_mul]
  calc |N.rowSum rows1 x| * |N.rowSum rows2 x| ≤ (ε * rows1.length) * rows2.length :=
        mul_le_mul h (N.abs_rowSum_le rows2 x) (abs_nonneg _) ((abs_nonneg _).trans h)
    _ = ε * (rows1.length * rows2.length) := by ring

theorem pairSum_le_right (rows1 rows2 : List ℕ) (x : Fin B → Word b) {ε : ℝ}
    (h : |N.rowSum rows2 x| ≤ ε * rows2.length) :
    |N.pairSum rows1 rows2 x| ≤ ε * (rows1.length * rows2.length) := by
  rw [pairSum_eq, abs_mul]
  calc |N.rowSum rows1 x| * |N.rowSum rows2 x| ≤ rows1.length * (ε * rows2.length) :=
        mul_le_mul (N.abs_rowSum_le rows1 x) h (abs_nonneg _) (Nat.cast_nonneg _)
    _ = ε * (rows1.length * rows2.length) := by ring

theorem coefWeight_append (c₁ c₂ : List ℕ) (y : Word b → Bool) :
    N.coefWeight (c₁ ++ c₂) y = N.coefWeight c₁ y + N.coefWeight c₂ y := by
  unfold coefWeight
  rw [List.countP_append]

end Net

end Thm6

end

end SelectiveLookup
