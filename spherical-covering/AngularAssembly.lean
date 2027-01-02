module

public import AngularCenter
public import AngularCone

@[expose] public section

noncomputable section
namespace SphericalCovering.AngularLoss
open Module SignedTangent

variable {n : ℕ} {K r t : ℝ} {R : Band}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Basis (Fin n) ℝ E}

/-- Scalar data for a band at the unique spherical threshold. -/
structure FieldTest (n : ℕ) (K t : ℝ) (R : Band) where
  c : ℝ
  shift : ℝ
  slope : ℝ
  H : ℝ → ℝ
  C : ℝ → ℝ
  b : ℝ → ℝ
  fields : DiagonalFields n K shift
  pos : 0 < c
  signs : CenterSigns n K c t R
  hH : Continuous H
  hC : Continuous C
  hb : Continuous b
  diagonal : fields.DiagonalTest c H C
  cone : fields.ConeTests R c t H C b
  nonneg : 0 ≤ slope
  cost : slope * SignedTangent.slope n t ≤ R.row.slopeCost
  support : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    R.row.intercept + slope * (s - tangentRoot n K t) ≤ b s

namespace FieldTest

variable (z : FieldTest n K t R)

include z in
theorem calibration (hr : R.Covers n K) (hs : SignedCondition B r)
    (he : K = n * Real.cos r ^ 2) (hu : ∀ i, ‖B i‖ = 1)
    (ht : t ∈ band n) (ht₀ : 0 < t) (hroot : SignedTangent.H n t = K * L n t)
    : Nonempty (Calibration B K R) := by
  obtain ⟨hn,hk,hkn,_⟩ := hr.bounds
  have hn' : 3 < (n:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hk₀ : 0 < K := by linarith
  have hk' : 1 < K := by linarith
  let d := regularD n K
  let a := regularA n K
  let D := chamberDeformation B d a
  let m := angularMean D d a K
  let m₀ := angularMean (0 : Operator (Fin n)) d a K
  let ℓ := tangentRoot n K t
  let β := tangentBeta n K z.c t
  let f₀ := tangentValue n z.c t
  let f := fun i => z.c * rayMean (basisForm B) i - f₀
  let f' := fun i => z.c * rayMean (regularForm n K) i - f₀
  obtain ⟨hl,hβ,hsl,hcurv⟩ := z.signs.bounds hn' hk₀ ht ht₀ hroot
  have hm := chamber_signed hs he d a
  refine ⟨{
    c := z.c, ℓ := ℓ, β := β, u := SignedTangent.slope n t,
    S₀ := meanCoordinate m₀, F := z.fields.regularF, f₀ := f₀, S := meanCoordinate m,
    slope := z.slope, shift := z.shift, B₀ := angularB₀ D d a K z.b,
    fields := z.fields,
    x₀ := tangentCoordinate (gram 0 d a) K ℓ m₀,
    p₀ := tangentExcess (gram 0 d a) K β m₀ f',
    x := tangentCoordinate (gram D d a) K ℓ m,
    p := tangentExcess (gram D d a) K β m f,
    P := z.fields.P B z.c z.H z.C, j := z.fields.J B z.C z.b, ξ := angularXi D d a K z.C,
    pos := z.pos, root := hl, beta := hβ, slopeLower := slope_nonneg hn' ht,
    slopeBound := hsl, curvature := hcurv,
    actual := actual_tangents hn' hu hs hk₀ he ht hroot z.pos,
    regular := regular_tangents hn' hk' (by linarith) ht hroot z.pos,
    centre := z.signs.price, diagonal := z.fields.regularF_bound hr,
    regularPriceSum := by
      rw [z.fields.regularF_eq hr z.hH z.hC z.c z.diagonal]
      exact regularPriceSum hn' hk₀ (by linarith) _ _,
    mean₀ := meanCoordinate_spec hn₀ m₀, mean := meanCoordinate_spec hn₀ m,
    nonneg := z.nonneg, cost := z.cost,
    support := angularB₀_support hm hn₀ hk₀ z.hb (meanCoordinate_spec hn₀ m) z.support,
    shiftBound := z.fields.shift_bound hr,
    cone := z.fields.cone_means hr hs he hu ht hroot z.hH z.hC z.hb z.pos z.cone,
    balance := z.fields.balance hr hs he z.hC z.hb,
    partition := z.fields.partition hr hs he z.hH z.hC z.c f₀
  }⟩

end FieldTest

/-- Both geometries use the same threshold. The certificate is required only
at that root and not on a neighborhood of the regular shape. -/
def AngularInputs (n : ℕ) (K : ℝ) (R : Band) : Prop :=
  ∀ t, t ∈ band n → 0 < t → H n t = K * L n t → Nonempty (FieldTest n K t R)

theorem AngularInputs.strict [FiniteDimensional ℝ E] (h : AngularInputs n K R)
    (hr : R.Covers n K) (hs : SignedCondition B r) (he : K = n * Real.cos r ^ 2)
    (hu : ∀ i, ‖B i‖ = 1) (hne : ¬ RegularChamber B K) :
    regularPrice n K < price (basisForm B) := by
  obtain ⟨hn,hk,hkn,_⟩ := hr.bounds
  obtain ⟨t, ⟨ht,ht₀,hroot⟩, _⟩ := threshold (n := (n:ℝ)) (K := K) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨z⟩ := h t ht ht₀ hroot
  obtain ⟨cal⟩ := z.calibration hr hs he hu ht ht₀ hroot
  exact cal.strict hr hs he hu hne

end SphericalCovering.AngularLoss
