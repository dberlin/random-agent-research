module

public import ChartRectangles

public import ChartEarlyRadiusPanel

@[expose] public section
namespace SphericalCovering.ChartEarly
open Real Set ChartGaussian ChartGaussian.Direct ChartConcentration

/-- The fourth-moment feasibility constraint gives an extra cap on the
physical displacement on every high-D subrectangle. -/
theorem Wide.cut {r u ρ ε χ D P l cap : ℝ} (hk : 2401/400 ≤ capParameter 41 r)
    (hu : u ∈ Icc (capParameter 41 r) 6.307) (hc : 0 ≤ χ) (he : 0 < ε)
    (hf : Rect.Feasible 41 D P ρ)
    (hp : P ≤ 2 * max (Rect.cut 41 χ ε (1-(u-1)/40))
      (Rect.cut 41 χ ε (2*(1-cos r^2)-(1-(u-1)/40))) ^ 2)
    (hl : l ≤ D) (hlt : 1 < l) (hcap : 0 ≤ cap) (hs : (7/8)^2 ≤ (l-1)*cap^2) : ε ≤ cap := by
  exact RadiusPanel.cut hk hu (by linarith only [hu.2]) (by norm_num) (by norm_num)
    hc he hf hp hl hlt hcap hs

theorem Sharp.cut {r u ρ ε χ D P l cap : ℝ} (hk : 2401/400 ≤ capParameter 41 r)
    (hu : u ∈ Icc (capParameter 41 r) 6.057) (hc : 0 ≤ χ) (he : 0 < ε)
    (hf : Rect.Feasible 41 D P ρ)
    (hp : P ≤ 2 * max (Rect.cut 41 χ ε (1-(u-1)/40))
      (Rect.cut 41 χ ε (2*(1-cos r^2)-(1-(u-1)/40))) ^ 2)
    (hl : l ≤ D) (hlt : 1 < l) (hcap : 0 ≤ cap) (hs : (7/8)^2 ≤ (l-1)*cap^2) : ε ≤ cap :=
  Wide.cut hk ⟨hu.1,by linarith only [hu.2]⟩ hc he hf hp hl hlt hcap hs

end SphericalCovering.ChartEarly
