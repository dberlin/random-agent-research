module

public import ChartEarlySignedWidePrice

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Family

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

private theorem test1 : priceTest 1 = true := by decide +kernel
private theorem test2 : priceTest 2 = true := by decide +kernel
private theorem test3 : priceTest 3 = true := by decide +kernel
private theorem test4 : priceTest 4 = true := by decide +kernel
private theorem test5 : priceTest 5 = true := by decide +kernel
private theorem test6 : priceTest 6 = true := by decide +kernel

theorem allPrices : Prices sheet 7 = true := by
  apply prices_of_test
  intro i hi
  interval_cases i
  · exact basePrice
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6

end SphericalCovering.ChartEarly.Signed.Family
