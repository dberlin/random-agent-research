module

public import ExteriorPlaneWeighted
public import ExteriorConeContractNorm

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
open Ops Finset Set

structure Field where
  data : ℕ → Data 53 223
  norm : ℚ
  error : ℚ

structure Moment where
  data : Data 53 223
  norm : ℕ → ℚ
  error : ℕ → ℚ

noncomputable section

structure Field.Correct (b : Field) (u : ℂ) (X f : ℝ) : Prop where
  witness : ∃ (p : ℕ → Plane) (r : ℕ → ℝ),
    (∀ i < 14, Models (b.data i) (p i) ∧ Plane.Box (p i) 23 1 ∧
      (∑ j ∈ range 53, (((p i).coeff 0).coeff j : ℂ)*u^j)/u^11 = (r i:ℂ)) ∧
    |(∑ i ∈ range 14, r i * cheb X i)/2^45| ≤ (b.norm:ℝ) ∧
    |f - (∑ i ∈ range 14, r i * cheb X i)/2^45| ≤ (b.error:ℝ)

structure Moment.Correct (b : Moment) (u : ℂ) (g : ℝ → ℝ) : Prop where
  witness : ∃ p : Plane, Models b.data p ∧ Plane.Box p 31 36 ∧
    let q := fun z => chebSum 36 (fun k =>
      ((∑ j ∈ range 53, ((p.coeff k).coeff j : ℂ)*u^j)/u^15).re) z / 2^45
    ∀ (order : ℕ) (a x : ℝ), a ∈ Icc (-2.25:ℝ) 3.25 → x ∈ Icc (-2.25:ℝ) 3.25 → x ≠ a →
      |atOrder order a x q| ≤ (b.norm order:ℝ) ∧
      |atOrder order a x (fun z => g z - q z)| ≤ (b.error order:ℝ)

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
