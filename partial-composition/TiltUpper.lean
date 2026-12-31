module

public import TiltExpansion

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Finset Real
variable {I : Type} [Fintype I] {w b v : I → ℝ} {g : Cube I → ℝ} {D t : ℝ}

lemma edge (hb : ∀ i, |b i| ≤ 1) (bound : ∀ x, |g x| ≤ 1) (v : I → ℝ) (y : ℝ) :
    ‖transform b v g (y*Complex.I)‖ ≤ ∏ i, gain (coordS b i) (v i) := by
  let f (i : I) (x : Bool) := (b i:ℂ) + (sgn x:ℂ)*ellipse (coordS b i) (v i) (y*Complex.I)
  refine le_trans (norm_unifAvg_le _) (le_trans
    (unifAvg_mono (g := fun x : Cube I => ∏ i, ‖f i (x i)‖) ?_) ?_)
  · intro x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← norm_prod]
    exact mul_le_of_le_one_left (norm_nonneg _) (bound x)
  rw [unifAvg_prod_factor_real (fun i x => ‖f i x‖)]
  refine le_of_eq (prod_congr rfl fun i _ => ?_)
  have hs : coordS b i^2 = 1 - b i^2 := by
    have h := sq_le_sq.mpr (show |b i| ≤ |(1:ℝ)| by simpa using hb i)
    exact sq_sqrt (by linarith)
  unfold f
  rw [boundary hs,boundary hs]
  simp [sgn]
  ring

/-- Upper half of (lawtilt). The per-coordinate shift may be any
    nonnegative value below its cost, in particular the clipped shift. -/
theorem upper (hb : ∀ i, |b i| ≤ 1) (ht : 0 ≤ t) (hv : ∀ i, 0 ≤ v i)
    (budget : ∀ i, v i ≤ t*w i) (bound : ∀ x, |g x| ≤ 1) (degree : HasWeightedDeg w D g) :
    |value b g| ≤ exp (t*D) * ∏ i, gain (coordS b i) (v i) := by
  have h := (support b hv budget ht degree).upper (edge hb bound v)
  rw [at_base,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

end PartialComposition.ProductLaw.Tilt
