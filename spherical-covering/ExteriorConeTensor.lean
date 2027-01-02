module

public import ExteriorConeModelCheck

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open BernsteinCone Set

/-- Scalar Bernstein controls, ordered by the four coordinates R, t, T, x. -/
abbrev Tensor (d₁ d₂ d₃ d₄ : ℕ) :=
  Fin (d₁+1) → Fin (d₂+1) → Fin (d₃+1) → Fin (d₄+1) → ℝ

namespace Tensor

/-- Local coordinates on a closed parameter box. -/
structure Point where
  R : Icc (0:ℝ) 1
  t : Icc (0:ℝ) 1
  T : Icc (0:ℝ) 1
  x : Icc (0:ℝ) 1

variable {d₁ d₂ d₃ d₄ : ℕ} {s : Strip}

def eval (p : Point) (f : Tensor d₁ d₂ d₃ d₄) : ℝ :=
  (bernstein d₁ p.R p.R.2.1 p.R.2.2).mean fun i =>
    (bernstein d₂ p.t p.t.2.1 p.t.2.2).mean fun j =>
      (bernstein d₃ p.T p.T.2.1 p.T.2.2).mean fun k =>
        (bernstein d₄ p.x p.x.2.1 p.x.2.2).mean (f i j k)

variable {A W V J : Tensor d₁ d₂ d₃ d₄}

/-- All four fields must use the same degrees and the same point. This
also covers degree zero and points on any face of the box. -/
theorem feasible (p : Point)
    (h : ∀ i j k l, Feasible s (A i j k l) (W i j k l) (V i j k l) (J i j k l)) :
    Feasible s (eval p A) (eval p W) (eval p V) (eval p J) := by
  unfold eval
  exact Feasible.mean _ fun i => Feasible.mean _ fun j =>
    Feasible.mean _ fun k => Feasible.mean _ (h i j k)

/-- Mix lower envelopes for price and weight and upper envelopes for the
absolute velocity and auxiliary field, including the model allowances. -/
theorem safe (p : Point) {n : ℕ} {K T a x : ℝ} {v : Model}
    (h : ∀ i j k l, Feasible s (A i j k l) (W i j k l) (V i j k l) (J i j k l))
    (hA : eval p A ≤ v.price s n K T a x - v.loss s n K T a x - 0.0021)
    (hW : eval p W ≤ v.weight s n K a x - 0.0001)
    (hV : |v.velocity K a x| + 0.0001 ≤ eval p V)
    (hJ : |v.aux s n K a x| + v.charge s K a x + 0.0021 ≤ eval p J) :
    v.Safe s n K T a x := by
  have hc : 0 ≤ v.charge s K a x := by
    have hdc : 0 ≤ (Left.dcShift s:ℝ) := by cases s <;> norm_num [Left.dcShift]
    unfold Model.charge
    positivity
  apply (feasible p h).widen hA hW
  · rwa [abs_of_nonneg (by positivity : 0 ≤ |v.velocity K a x| + 0.0001)]
  · rwa [abs_of_nonneg (by positivity : 0 ≤ |v.aux s n K a x| + v.charge s K a x + 0.0021)]

end Tensor
end SphericalCovering.AngularLoss.Exterior.C16.Cone
