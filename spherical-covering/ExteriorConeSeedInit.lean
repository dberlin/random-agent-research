module

public import ExteriorConePlaneRows
public import ExteriorDefect

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
open Laurent Laurent.Z AxisPolynomial

noncomputable abbrev mid := C16.Seed.center

variable {n s w : ℕ} {u : ℂ} {τ : ℝ}

theorem initialM (hn : 41 ≤ (n : ℝ)) :
    |angularM n 0 - mid C14.coeff₀ (1/n)| ≤ 1.9/10^20 := by
  refine (C16.Seed.mass_initial (p := fun _ => mid C14.coeff₀ (1/n)) hn ?_).trans ?_
  · rw [mid, sub_self, abs_zero]; norm_num
  · norm_num

theorem initialN (hn : 41 ≤ (n : ℝ)) :
    |angularN n 0 - mid C14.coeff₁ (1/n)| ≤ 1.9/10^20 := by
  refine (C16.Seed.retained_initial (p := fun _ => mid C14.coeff₁ (1/n)) hn ?_).trans ?_
  · rw [mid, sub_self, abs_zero]; norm_num
  · norm_num

theorem initialG (n : ℕ) : angularG₀ n 0 = 1 := by simp [angularG₀]

/-- Horner evaluation with the reciprocal dimension in the first Laurent coordinate. -/
def packedCorrection : List ℤ → Laurent s w
  | [] => 0
  | a :: l => tau * (rat a 1 + packedCorrection l)

def packedMid (l : List ℤ) : Laurent s w :=
  rat C16.Seed.midpoint.num C16.Seed.midpoint.den *
    (1 + packedCorrection l * rat 1 C14.den.natAbs)

private lemma scalarCorrection (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ))
    (l : List ℤ) : Scalar u (packedCorrection l : Laurent s w) (fun _ => τ * P.row τ l) := by
  induction l with
  | nil => simpa [P.row, Dense.eval, packedCorrection] using (Scalar.zero (s := s) (w := w) u)
  | cons a l ih =>
    have ha : Scalar u (rat a 1 : Laurent s w) (fun _ => (a : ℝ)) := by
      simpa using Scalar.rat (s := s) (w := w) u a (d := 1) (by decide)
    exact (Scalar.tauParam hu he).mul (ha.add ih hu)

theorem scalarMid (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ))
    (l : List ℤ) : Scalar u (packedMid l : Laurent s w) (fun _ => mid l τ) := by
  have hd : Scalar u (rat 1 C14.den.natAbs : Laurent s w) (fun _ => 1/(C14.den : ℝ)) := by
    convert Scalar.rat u 1 (d := C14.den.natAbs) (by decide) using 1
    norm_num [C14.den]
  rw [mid, C16.Seed.center, Rat.cast_def, div_eq_mul_one_div _ (C14.den : ℝ)]
  exact (Scalar.rat u C16.Seed.midpoint.num C16.Seed.midpoint.den_pos).mul
    ((Scalar.one u).add ((scalarCorrection hu he l).mul hd) hu)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
