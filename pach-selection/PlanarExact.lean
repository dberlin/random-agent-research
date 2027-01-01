module

public import PlanarFinite
public import PlanarArea
public import LogHeadline

@[expose] public section
namespace PachSelection
open OppositeThirds PlanarPacking

theorem selection_upper_two : selectionConstant 2 ≤ 1/6 := by
  refine selectionConstant_le (by norm_num) fun c _ h => ?_
  exact (LogLift.finite_upper (by decide) h).trans regular_upper_two

theorem selectionConstant_two : selectionConstant 2 = 1/6 :=
  selection_upper_two.antisymm selection_lower_two

theorem measureSelectionConstant_two : measureSelectionConstant 2 = 1/6 :=
  ((measureSelectionConstant_le 2).trans selection_upper_two).antisymm measure_guarantees_two.le_constant

theorem regularSolidAngle_two : regularSolidAngle 2 = 1/6 :=
  regular_upper_two.antisymm (LogLift.finite_upper (by decide) guarantees_two)

end PachSelection
