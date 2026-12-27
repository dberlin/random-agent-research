module

public import GapOdd
public import GapBinary
public import GapRanks
public import GapExtend

@[expose] public section
noncomputable section
namespace PureWords
open Gap

private theorem polynomial_witness (F : Type*) [Field F] (r : ℕ) (hr : 2^20000000 ≤ r) : Result F r := by
  by_cases hz : (2:F) = 0
  · exact Gap.binary F hz r hr
  · exact Gap.odd F hz r hr

/-- One missing diagonal, order four. The two private axes are unrestricted
on the boxes, and no value of a collision block is tested by `BorderAt`. -/
theorem polynomial_gap (F : Type*) [Field F] (r : ℕ) (hr : 2^20000000 ≤ r) :
    ∃ (I W : Type) (_ : Fintype I) (_ : Fintype W) (T : I → I → W → W → F) (b e : ℕ),
      IsLeast {s | CutBound T s} r ∧ IsLeast {s | BorderAt T s} b ∧
      IsLeast {s | Completes T s} e ∧ (r:ℝ)^(1+1/7000:ℝ) ≤ b ∧ b ≤ e :=
  ranks (polynomial_witness F r hr)

/-- Every order four plus `m`, with the same finite universe on all axes.
The rank tests concern all disjoint boxes and all injective addresses. -/
theorem polynomial_gap_all_orders (F : Type*) [Field F] (r : ℕ) (hr : 2^20000000 ≤ r) (m : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (T : (Slot m → H) → F) (b e : ℕ),
      IsLeast {s | Boxes T s} r ∧ IsLeast {s | Closure T s} b ∧
      IsLeast {s | Completion T s} e ∧ (r:ℝ)^(1+1/7000:ℝ) ≤ b ∧ b ≤ e :=
  higher (polynomial_witness F r hr) m

end PureWords
end

#check PureWords.polynomial_gap
#print axioms PureWords.polynomial_gap
#check PureWords.polynomial_gap_all_orders
#print axioms PureWords.polynomial_gap_all_orders
