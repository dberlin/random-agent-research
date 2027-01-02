module

public import ExteriorConeBandRadius
public import ExteriorConeCleared

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Laurent Backward.Cleared

/-- One stencil in the radial modes and two bivariate shifts. There is no
rounded reciprocal in the residual, even at the extreme radius. -/
def cleared (s : Strip) (t v : Band) : Band :=
  times omt (radius s (t + times (rat 4 11) v)) -
    times (rat 8 11 * tilt) (radius s (radius s v) - v)

noncomputable section
variable {s : Strip} {R τ T : ℝ} {u v y z : ℂ} {n : ℕ} {p q : Band}

lemma Realizes.cleared (hp : Realizes u v (xCoord s R) n p y)
    (hq : Realizes u v (xCoord s R) n q z) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (ht : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ)) :
    Realizes u v (xCoord s R) (n+2) (Slab.cleared s p q)
      ((D R τ:ℂ)*y - (E R τ T:ℂ)*z) := by
  have h₁ := ((hp.add (hq.times (eval_rat u v 4 (b := 11) (by decide)))).radius.times
    (eval_omt hu hv he)).up
  have h₂ := (hq.radius.radius.sub hq.up.up).times
    ((eval_rat u v 8 (b := 11) (by decide)).mul (eval_tilt hu hv ht))
  convert h₁.sub h₂ using 1
  · rfl
  unfold E D
  push_cast
  ring

/-- The slice values need not be declared real. The physical recurrence
uses their real parts and the norm controls the projected residual. -/
theorem charge_residual (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (ht : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ))
    (hr : |xCoord s R| ≤ 1) {a b : ℕ → Band} {c f : ℕ → ℂ}
    (ha : ∀ i, Realizes u v (xCoord s R) n (a i) (c i))
    (hb : ∀ i, Realizes u v (xCoord s R) n (b i) (f i)) (k : ℕ) :
    |residual R τ T (fun i => (c i).re) (fun i => (f i).re) k| ≤
      (charge (n+2) (cleared s (b k - a k + b (k+2)) (b (k+1))):ℝ) := by
  have h := (((hb k).sub (ha k)).add (hb (k+2))).cleared (hb (k+1)) hu hv he ht
  have hh := (Complex.abs_re_le_norm _).trans (h.bound hu hv hr)
  simpa only [Backward.Cleared.residual,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul] using hh

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
