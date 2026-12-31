module

public import TiltModes

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Real

/-- The transformed Walsh coordinate has two opposite frequencies. -/
def major (s v : ℝ) := (1+s)/2*exp (-v)
def minor (s v : ℝ) := (1-s)/2*exp v
def gain (s v : ℝ) := cosh v - s*sinh v

def ellipse (s v : ℝ) (z : ℂ) :=
  (major s v : ℂ)*Complex.exp ((↑(-v):ℂ)*z) + (minor s v : ℂ)*Complex.exp (v*z)

lemma gain_eq (s v : ℝ) : gain s v = major s v + minor s v := by
  rw [gain,cosh_eq,sinh_eq,major,minor]
  ring

lemma ellipse_base (s v : ℝ) : ellipse s v (-1) = 1 := by
  rw [ellipse,Complex.ofReal_neg,neg_mul_neg,mul_one,mul_neg,mul_one,← Complex.ofReal_neg,
    ← Complex.ofReal_exp,← Complex.ofReal_exp,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  suffices major s v * exp v + minor s v * exp (-v) = 1 by rw [this,Complex.ofReal_one]
  rw [major,minor,mul_assoc,mul_assoc,← exp_add,← exp_add,neg_add_cancel,add_neg_cancel,exp_zero]
  ring

lemma ellipse_modes (s : ℝ) {v : ℝ} (hv : 0 ≤ v) : Modes (-v) (ellipse s v) :=
  (Modes.single (-v) (major s v)).add ((Modes.single v (minor s v)).mono (neg_le_self hv))

private lemma identity {s b : ℝ} (hs : s^2 = 1-b^2) (v : ℝ) :
    gain s v ^ 2 = (minor s v - major s v)^2 + b^2 := by
  have h : 4*major s v * minor s v = b^2 := by
    unfold major minor
    have he : exp (-v)*exp v = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
    linear_combination -hs + (1-s^2)*he
  rw [gain_eq]
  linarith only [h]

lemma gain_lower {s b : ℝ} (hs : s^2 = 1-b^2) (v : ℝ) : |b| ≤ gain s v := by
  have e : |s| ≤ 1 := by nlinarith [sq_abs s,sq_nonneg b]
  have p : 0 ≤ gain s v := by
    rw [gain_eq,major,minor]
    exact add_nonneg (mul_nonneg (by linarith [(abs_le.mp e).1]) (exp_pos _).le)
      (mul_nonneg (by linarith [(abs_le.mp e).2]) (exp_pos _).le)
  apply le_of_sq_le_sq _ p
  rw [sq_abs,identity hs]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma axes (s v y : ℝ) :
    (ellipse s v (y*Complex.I)).re = gain s v * cos (v*y) ∧
    (ellipse s v (y*Complex.I)).im = (minor s v-major s v)*sin (v*y) := by
  rw [ellipse,← mul_assoc (↑(-v):ℂ),← mul_assoc (v:ℂ),← Complex.ofReal_mul,← Complex.ofReal_mul,
    neg_mul,gain_eq]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg]
  constructor <;> ring

/-- Exact modulus on the imaginary axis. The two signs average to
    `gain`, so the proof loses no dimension-dependent factor. -/
theorem boundary {s b : ℝ} (hs : s^2 = 1-b^2) (v y : ℝ) (x : Bool) :
    ‖(b:ℂ) + (sgn x:ℂ)*ellipse s v (y*Complex.I)‖ = gain s v + sgn x*b*cos (v*y) := by
  have bound : |sgn x*b*cos (v*y)| ≤ gain s v := by
    rw [abs_mul,abs_mul,abs_sgn,one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (gain_lower hs v)
  refine (sq_eq_sq₀ (norm_nonneg _) (by linarith only [(abs_le.mp bound).1])).mp ?_
  rw [Complex.sq_norm,Complex.normSq_apply]
  obtain ⟨r,i⟩ := axes s v y
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_add,zero_mul,sub_zero,add_zero,r,i]
  cases x <;> simp [sgn] <;>
    linear_combination (minor s v-major s v)^2 * sin_sq_add_cos_sq (v*y) +
      (cos (v*y)^2-1) * identity hs v

end PartialComposition.ProductLaw.Tilt
