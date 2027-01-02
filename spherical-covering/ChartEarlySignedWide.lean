module

public import ChartEarlySignedWideTail
public import ChartEarlyWideLedger
public import ChartEarlyWideRadius

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Family
open Set ChartAssembly
noncomputable section
variable {r : ℝ}

private lemma ordinary (i : ℕ) (hi : i < 7) (u : ℝ)
    (hu : u ∈ Icc (Wide.edge i:ℝ) (Wide.edge (i+1):ℝ)) : Regular u (sheet i) :=
  ⟨Wide.ledger_checks hi hu Window.sample,Wide.zero_at hi hu⟩

private lemma caps (hK : 2401/400 ≤ capParameter 41 r) (u : ℝ)
    (hu : u ∈ Icc (capParameter 41 r) 6.307) : Caps r u := by
  intro ε χ D P l cap ρ hc he hf hp hl hlt hcap hs
  exact Wide.cut hK hu hc he hf hp hl hlt hcap hs

private theorem initialPanels (h : Raised.Trunk19) (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (25/4))
    {n : ℕ} (hn : n ≤ 7) (hp : Prices sheet n = true)
    (hend : ∀ u : ℝ, u ≤ 6.307 → (capParameter 41 r ≤ 6.05 → u ≤ 6.105) → u ≤ Wide.edge n) :
    Inputs 41 r := by
  obtain ⟨a,_,ha⟩ := Wide.first hK
  apply Family.range a h hK.1 (edge := Wide.edge) (by decide +kernel) hp
    (fun i hi => ordinary i (lt_of_lt_of_le hi hn)) (caps hK.1)
  intro u hu
  obtain ⟨ht,he,hr⟩ := ha u hu
  exact ⟨ht,hend u ht he,fun ρ χ hρ hρ' => (hr ρ χ hρ hρ').2⟩

theorem through605 (h : Raised.Trunk19) (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) 6.05) :
    Inputs 41 r := by
  apply initialPanels h ⟨hK.1,by linarith only [hK.2]⟩ (by decide : 1 ≤ 7) base
  intro u _ he
  rw [show Wide.edge 1 = 6105/1000 by decide +kernel]
  push_cast
  linarith only [he hK.2]

theorem through625 (h : Raised.Trunk19) (hK : capParameter 41 r ∈ Icc (2401/400:ℝ) (25/4)) :
    Inputs 41 r := by
  apply initialPanels h hK le_rfl allPrices
  intro u ht _
  rw [show Wide.edge 7 = 6307/1000 by decide +kernel]
  push_cast
  linarith only [ht]

end
end SphericalCovering.ChartEarly.Signed.Family
