module

public import ExteriorConeBands
public import ExteriorConeMiddleChart

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Laurent Set

/-- The radius is `(r + 2*h*X)/d` in the strip's radial coordinate. -/
def radiusParams : Strip → ℤ × ℤ × ℕ
  | .first => (966,83,800)
  | .second => (682,59,400)
  | .third => (178,9,80)

def radius (s : Strip) (p : Band) : Band :=
  let a := radiusParams s
  times (rat a.1 a.2.2) p + times (rat a.2.1 a.2.2) (near p)

variable {s : Strip} {u v z : ℂ} {n : ℕ} {p : Band}

theorem Realizes.radius {R : ℝ} (hp : Realizes u v (xCoord s R) n p z) :
    Realizes u v (xCoord s R) (n+1) (Slab.radius s p) ((R:ℂ)*z) := by
  have hd : 0 < (radiusParams s).2.2 := by cases s <;> decide
  have h := (hp.up.times (eval_rat u v (radiusParams s).1 hd)).add
    (hp.near.times (eval_rat u v (radiusParams s).2.1 hd))
  unfold Slab.radius
  convert h using 1
  cases s <;> norm_num [radiusParams, xCoord] <;> ring

theorem lower_D {R τ : ℝ} (hr : |xCoord s R| ≤ 1) (ht : τ ∈ Icc (0:ℝ) (1/41)) :
    Middle.low s * (40/41) ≤ R*(1-τ) := by
  have hl : Middle.low s ≤ R := by
    have h := (abs_le.mp hr).1
    cases s <;> norm_num [Middle.low, xCoord] at h ⊢ <;> linarith
  have hp : 0 ≤ Middle.low s := by cases s <;> norm_num [Middle.low]
  exact mul_le_mul hl (by linarith only [ht.2]) (by norm_num) (hp.trans hl)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
