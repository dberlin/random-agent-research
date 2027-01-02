module

public import AngularRootGuideTail
public import AngularRootDiffError

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Set Exterior.C16
open Exterior.C16.Cone (diffAt)

local notation "I" => Icc (-3.5:ℝ) 3.5

/-- The guide and its finite series provide the same uniform error budget
for values and for both noncoincident divided differences. -/
theorem guide_divided {x r : ℝ} (hx : x ∈ I) (hr : r ∈ I) (hne : x ≠ r) :
    let f := angularG₀ 46
    let g := Gseries 46 1122
    DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ g r ∧
    |f x - g x| ≤ 1/10^100 ∧ |diffAt r f x - diffAt r g x| ≤ 1/10^100 ∧
    |diffAt r (diffAt r f) x - diffAt r (diffAt r g) x| ≤ 1/10^100 := by
  intro f g
  have hp (y : ℝ) (hy : y ∈ I) : 0 < 1-y^2/((46:ℕ):ℝ) := by
    push_cast
    nlinarith [hy.1,hy.2]
  have hf : DifferentiableAt ℝ f r := (G_deriv (hp r hr)).differentiableAt
  have hg : DifferentiableAt ℝ g r := Gseries_diff 46 1122 r
  have hd (y : ℝ) (hy : y ∈ I) : DifferentiableAt ℝ (f-g) y :=
    (guide_derivatives (hp y hy)).1.differentiableAt
  have hdd (y : ℝ) (hy : y ∈ I) : DifferentiableAt ℝ (deriv (f-g)) y :=
    (guide_derivatives (hp y hy)).2.differentiableAt
  exact ⟨hf,hg,(guide_tail hx).1,first_error hr hx hne hd (fun _ hy => (guide_tail hy).2.1),
    second_error hr hx hne hf hg hd hdd (fun _ hy => (guide_tail hy).2.2)⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell
