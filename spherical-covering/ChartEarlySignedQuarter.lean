module

public import ChartEarlySignedQuarterRows
public import ChartEarlyQuarterLedger
public import ChartEarlyQuarterRadius

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Family
open Set ChartAssembly
noncomputable section

private theorem ordinaryQuarter : Signed.Quarter.Regular := by
  intro i hi u hu
  exact ⟨ChartEarly.Quarter.ledger_checks hi hu Window.sample,ChartEarly.Quarter.zero_at hi hu⟩

theorem through650 {r : ℝ} (h : Raised.Trunk19) (hK : capParameter 41 r ∈ Icc (25/4:ℝ) (13/2)) :
    Inputs 41 r := by
  obtain ⟨a,_,ha⟩ := ChartEarly.Quarter.first hK
  refine Signed.Quarter.assemble h ordinaryQuarter hK.1 ?_ a ?_
  · intro u hu ε χ D P l cap ρ hc he hf hp hl hlt hcap hs
    exact ChartEarly.Quarter.cut hK.1 hu hc he hf hp hl hlt hcap hs
  · intro u hu
    obtain ⟨ht,hr⟩ := ha u hu
    exact ⟨ht,fun ρ χ hρ hρ' => (hr ρ χ hρ hρ').2⟩

end
end SphericalCovering.ChartEarly.Signed.Family
