module

public import Mathlib

@[expose] public section
namespace GaussianOrthoplex

noncomputable section

/-- Unnormalized Gaussian density with a linear tilt. -/
def tiltWeight (α x : ℝ) : ℝ := Real.exp (α * x - x ^ 2 / 2)

/-- Unnormalized integral against the tilted Gaussian on `[-h,h]`. -/
def tiltIntegral (h α : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-h)..h, f x * tiltWeight α x

/-- Expectation against the tilted Gaussian restricted to `[-h,h]`. -/
def tiltMean (h α : ℝ) (f : ℝ → ℝ) : ℝ :=
  tiltIntegral h α f / tiltIntegral h α (fun _ => 1)

theorem tiltWeight_pos (α x : ℝ) : 0 < tiltWeight α x := Real.exp_pos _

theorem continuous_tiltWeight (α : ℝ) : Continuous (tiltWeight α) := by
  unfold tiltWeight
  fun_prop

theorem tiltIntegral_one_pos (α : ℝ) {h : ℝ} (hh : 0 < h) :
    0 < tiltIntegral h α (fun _ => 1) := by
  simp only [tiltIntegral, one_mul]
  exact intervalIntegral.integral_pos (by linarith) (continuous_tiltWeight α).continuousOn
    (fun x _ => (tiltWeight_pos α x).le) ⟨h, ⟨by linarith, le_rfl⟩, tiltWeight_pos α h⟩

theorem tiltMean_sq_nonneg (α : ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ tiltMean h α (fun x => x ^ 2) := by
  refine div_nonneg ?_ (tiltIntegral_one_pos α hh).le
  exact intervalIntegral.integral_nonneg (by linarith)
    (fun x _ => mul_nonneg (sq_nonneg x) (tiltWeight_pos α x).le)

end
end GaussianOrthoplex
