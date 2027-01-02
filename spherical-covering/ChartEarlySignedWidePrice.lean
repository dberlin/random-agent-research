module

public import ChartEarlySignedRange
public import ChartEarlyWideData

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Family
open DirectRows

def sheet (i : ℕ) : Sheet := ⟨Wide.row i,Wide.zero i,Wide.den i⟩

def priceTest (i : ℕ) := decide (0 < (sheet i).den.lo) &&
  mesh.all fun z => bands.all fun a => passesAt (sheet i) a z

lemma prices_of_test {n : ℕ} (h : ∀ i < n, priceTest i = true) : Prices sheet n = true := by
  exact List.all_eq_true.mpr fun i hi => h i (List.mem_range.mp hi)

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

theorem basePrice : priceTest 0 = true := by decide +kernel

theorem base : Prices sheet 1 = true := by
  apply prices_of_test
  intro i hi
  have hi' : i = 0 := by omega
  exact hi' ▸ basePrice

end SphericalCovering.ChartEarly.Signed.Family
