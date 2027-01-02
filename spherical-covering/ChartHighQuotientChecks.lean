module

public import ChartHighQuotient101

@[expose] public section
namespace SphericalCovering.ChartHighQuotient.First
open ChartHighFrame101 ChartGaussian.TestData ChartGaussian.Moments.Mass.Taylor

noncomputable def psi : Enclosure := ⟨0,120000⟩

set_option maxRecDepth 30000 in
theorem low : cap.h.check 0.415961643094 0.41284 0.41909 = true ∧
    (cap.psi ChartHighSine.t).check 55075 0 120000 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
theorem high :
    cap.H.check 0.415789669066 0.41265 0.41893 = true ∧
    cap.ell.check 0.022855035335 0.022642 0.023068 = true ∧
    cap.gap.check 0.019088119411 0.018896 0.019280 = true ∧
    cap.mult.check 1198.283833125407 1171 1226 = true ∧
    cap.line.check 0.022647385518 0.022434 0.022861 = true ∧
    cap.k₁.check 0.000480546407 0.0004721 0.00048899 = true ∧
    cap.k₂.check 0.000398102521 0.00038941 0.00040679 = true := by
  decide +kernel

theorem quotients (order : ℕ) (path : JetBall.PricePath 101 order (43/250))
    (hd : (data order path).input.delta.Checks (hull psi).delta (-1) 1) :
    (data order path).input.Quotients (hull psi) := by
  have f := fits order path
  obtain ⟨h,t⟩ := low
  obtain ⟨H,e,g,m,l,k,j⟩ := high
  refine ⟨f.h.checks _ _ _ ?_ ?_ h,f.H.checks _ _ _ ?_ ?_ H,
    f.ell.checks _ _ _ ?_ ?_ e,f.gap.checks _ _ _ ?_ ?_ g,
    f.mult.checks _ _ _ ?_ ?_ m,f.line.checks _ _ _ ?_ ?_ l,
    f.k₁.checks _ _ _ ?_ ?_ k,f.k₂.checks _ _ _ ?_ ?_ j,
    (psi_fits order path).checks _ _ _ ?_ ?_ t,hd⟩
  all_goals norm_num [hull,psi]

end SphericalCovering.ChartHighQuotient.First
