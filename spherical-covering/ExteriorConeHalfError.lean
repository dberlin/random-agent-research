module

public import ExteriorConeHeadSlab
public import ExteriorConeRestrict
public import ExteriorConeRestrictionMatrix
public import ExteriorConeMiddleHead

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle.Restriction
open Slab SignedControl Finset Set

variable {s : Strip} {side : Bool} {m : Matrix} {u v : ℂ} {R τ T x : ℝ}
    {p : Tensor.Point} {dR dt dT dx : ℕ} {b : Table} {z : ℕ → ℂ}

/-- All channels use the same two phase choices and physical subbox. -/
structure OnChart (s : Strip) (side : Bool) (m : Matrix) (u v : ℂ) (R τ T x : ℝ)
    (p : Tensor.Point) : Prop where
  chart : Chart s side R τ T x p
  mat : check s side m = true
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)
  ht : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ)

lemma unit_bound (t : Icc (0:ℝ) 1) : |2*t.val-1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [t.2.1,t.2.2]

namespace OnChart
variable (g : OnChart s side m u v R τ T x p)
include g

lemma affine_error (i : ℕ) (hi : i < 32) :
    |cheb ((x-0.5)/2.75) i - ∑ j ∈ range 32, (m i j:ℝ)/2^38 * cheb (2*p.x.val-1) j| ≤
      32/2^39 := by
  rw [g.chart.normalized.2.2.2]
  exact mode_bound g.mat hi (unit_bound p.x)

lemma seed_bound (hz : Slab.Decodes u v (xCoord s R) b z) :
    |poly z x| ≤ (Slab.cost m b 0:ℝ) := by
  rw [g.chart.normalized.1] at hz
  exact hz.restrict_zero g.hu g.hv (unit_bound p.R) (unit_bound p.x) g.affine_error

lemma error (head : Net dR dt dT dx) (channel : SignedControl.Control → ℤ)
    (hR : dR ≤ 9) (hx : dx ≤ 31) (hz : Slab.Decodes u v (xCoord s R) b z) :
    |Tensor.chebSum p (head.headTicks channel) - poly z x| ≤
      (Slab.cost m b (headBand head channel):ℝ) := by
  have he := g.he
  have ht := g.ht
  rw [g.chart.normalized.2.1] at he
  rw [g.chart.normalized.2.2.1] at ht
  obtain ⟨w,hw,eq⟩ := headBand_realizes head channel p hR hx g.hu g.hv he ht
  rw [g.chart.normalized.1] at hz
  rw [eq]
  exact hz.restrict_error hw g.hu g.hv (unit_bound p.R) (unit_bound p.x) g.affine_error

end OnChart
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle.Restriction
