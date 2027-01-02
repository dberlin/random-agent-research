module

public import ChartEarlySignedQuarterPrices
public import ChartEarlySignedTransport
public import ChartEarlySignedWide
public import ChartEarlyQuarterStrips

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Quarter
open Set ChartAssembly ChartConcentration
noncomputable section

variable {r u : ℝ}

def Regular : Prop := ∀ i < 6, ∀ u ∈ Icc (ChartEarly.Quarter.edge i:ℝ)
    (ChartEarly.Quarter.edge (i+1):ℝ), Family.Regular u (sheet i)

/-- No new bank is necessary on the overlapping ordinary-parameter
interval. All seven previous ledgers have the same displacement mesh. -/
private lemma overlap (h : Raised.Trunk19) (hk : 25/4 ≤ capParameter 41 r)
    (hu : u ∈ Icc (capParameter 41 r) 6.307) : Transport.Law r u := by
  have hl : (Wide.edge 0:ℝ) < u := by
    rw [show Wide.edge 0 = 6057/1000 by decide +kernel]
    push_cast
    linarith only [hk,hu.1]
  have ht : u ≤ (Wide.edge 7:ℝ) := by
    rw [show Wide.edge 7 = 6307/1000 by decide +kernel]
    push_cast
    linarith only [hu.2]
  obtain ⟨i,hi,hui⟩ := Family.locate hl ht
  exact Transport.previous (s := Family.sheet i) h (by linarith only [hk]) hu.1 (by linarith only [hu.2])
    ⟨Wide.ledger_checks hi hui Window.sample,Wide.zero_at hi hui⟩
    (Family.panel_of_prices Family.allPrices hi)

lemma law (h : Raised.Trunk19) (ok : Regular) (hk : 25/4 ≤ capParameter 41 r)
    (hu : u ∈ Icc (capParameter 41 r) 6.565) : Transport.Law r u := by
  rcases le_or_gt u (6.307:ℝ) with h₀|h₀
  · exact overlap h hk ⟨hu.1,h₀⟩
  have hl : (ChartEarly.Quarter.edge 0:ℝ) < u := by
    rw [show ChartEarly.Quarter.edge 0 = 6307/1000 by decide +kernel]
    push_cast
    linarith only [h₀]
  have ht : u ≤ (ChartEarly.Quarter.edge 6:ℝ) := by
    rw [show ChartEarly.Quarter.edge 6 = 6565/1000 by decide +kernel]
    push_cast
    linarith only [hu.2]
  obtain ⟨i,hi,hui⟩ := Family.locate hl ht
  have hp : (pack.K:ℝ) ≤ capParameter 41 r := by
    change ((25/4:ℚ):ℝ) ≤ _
    push_cast
    exact hk
  exact Transport.shifted h verified hp hu.1 (by linarith only [hu.2]) (ok i hi u hui) (prices i hi)

lemma assemble (h : Raised.Trunk19) (ok : Regular) (hk : 25/4 ≤ capParameter 41 r)
    (hc : ∀ u ∈ Icc (capParameter 41 r) 6.565, Family.Caps r u) (a : Initial 41 r)
    (ha : ∀ u ∈ Icc (capParameter 41 r) (capParameter 41 r+41*a.gap), u ≤ 6.565 ∧
      ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ 39 → ∀ x R : ℚ, RadiusPanel.quarter.ok x R = true →
        (x:ℝ) ≤ ρ → Radius a u ρ χ R) : Inputs 41 r := by
  refine ⟨a,?_⟩
  intro u hu _ ρ hρ hρ' χ _
  obtain ⟨ht,hr⟩ := ha u (by simpa using hu)
  norm_num at hρ'
  have hull : u ∈ Icc (capParameter 41 r) 6.565 := ⟨hu.1,ht⟩
  apply Transport.row a (law h ok hk hull) (hc u hull) ρ χ hρ hρ' (Real.sqrt_nonneg _)
  · dsimp only [χ]
    rw [show ((41:ℕ):ℝ)-2 = 39 by norm_num,Real.sq_sqrt (by positivity)]
  intro w hw hx
  exact hr ρ χ hρ hρ' _ _ (List.all_eq_true.mp ChartEarly.Quarter.strips w hw) hx

end
end SphericalCovering.ChartEarly.Signed.Quarter
