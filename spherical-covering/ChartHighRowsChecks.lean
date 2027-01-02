module

public import ChartHighRowsTest

@[expose] public section
namespace SphericalCovering.ChartHighRows

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem budgets : (List.range 80).all (fun j => pass j (propose j)) = true := by
  decide +kernel

theorem budget {j : ℕ} (hj : j < 80) : pass j (propose j) = true :=
  List.all_eq_true.mp budgets j (List.mem_range.mpr hj)

end SphericalCovering.ChartHighRows
