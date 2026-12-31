module

public import PachSymmetricMoments

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open MeasureTheory ProbabilityTheory

/-- The two extra powers leave a gap at least `2 x²(1-x)²`. This is
strict for `0<x<1`, including the constant factor `x=1/2`. -/
lemma complementary_gap (m : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (he : x+y = 1) :
    x^2+y^2+(x^(m+2)+y^(m+2)) < 1+(x^(m+4)+y^(m+4)) := by
  have h (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) : u^(m+2)-u^(m+4) ≤ u^2*(1-u^2) := by
    rw [show m+4 = m+2+2 by omega,pow_add u (m+2),← mul_one_sub]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu.le hu' (by omega))
      (sub_nonneg.mpr (pow_le_one₀ hu.le hu'))
  have h₁ := h x hx (by linarith)
  have h₂ := h y hy (by linarith)
  have h₃ : x^2+y^2+x^2*(1-x^2)+y^2*(1-y^2)+2*x^2*y^2 = 1 := by
    rw [show y = 1-x by linarith]; ring
  linarith only [h₁,h₂,h₃,mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hy)]

namespace SymmetricFactor
variable (F : SymmetricFactor)

lemma reflected (j : ℕ) : (∫ x, F.T (-x)^j ∂standard) = F.moment j := by
  have he : standard.map (fun x : ℝ => -x) = standard := by simp [standard,gaussianReal_map_neg]
  unfold moment
  rw [← integral_map (by fun_prop : AEMeasurable (fun x : ℝ => -x) standard)
    (F.meas.pow_const j).aestronglyMeasurable,he]

lemma integrable_reflected (j : ℕ) : Integrable (fun x => F.T (-x)^j) standard := by
  by_contra h
  exact (F.moment_pos j).ne' ((F.reflected j).symm.trans (integral_undef h))

def pair (j : ℕ) (x : ℝ) := F.T x^j+F.T (-x)^j

lemma pair_integrable (j : ℕ) : Integrable (F.pair j) standard :=
  (F.integrable j).add (F.integrable_reflected j)

lemma pair_integral (j : ℕ) : (∫ x, F.pair j x ∂standard) = 2*F.moment j := by
  unfold pair
  rw [two_mul,integral_add (F.integrable j) (F.integrable_reflected j),F.reflected]
  rfl

lemma half : F.moment 1 = 1/2 := by
  have h := F.pair_integral 1
  have he (x : ℝ) : F.pair 1 x = 1 := by unfold pair; rw [F.symm,pow_one,pow_one]; ring
  simp only [he,integral_const,probReal_univ,one_smul] at h
  linarith only [h]

lemma moment_lt_half (n : ℕ) : F.moment (n+2) < 1/2 := by
  have h := integral_positive ((F.integrable 1).sub (F.integrable (n+2))) (fun x => by
    change 0 < F.T x^1-F.T x^(n+2)
    rw [pow_one,sub_pos]
    refine lt_of_le_of_lt (pow_le_pow_of_le_one (F.pos x).le (F.lt x).le (show 2 ≤ n+2 by omega)) ?_
    rw [sq]
    exact mul_lt_of_lt_one_right (F.pos x) (F.lt x))
  change 0 < ∫ x, (F.T x^1 - F.T x^(n+2)) ∂standard at h
  rw [integral_sub (F.integrable 1) (F.integrable (n+2))] at h
  change 0 < F.moment 1 - F.moment (n+2) at h
  rwa [F.half,sub_pos] at h

lemma pair_gap (m : ℕ) : F.moment 2 + F.moment (m+2) < 1/2 + F.moment (m+4) := by
  have hi : Integrable (fun x => 1 + F.pair (m+4) x) standard :=
    (integrable_const (μ := standard) (1:ℝ)).add (F.pair_integrable (m+4))
  have hj : Integrable (fun x => F.pair 2 x + F.pair (m+2) x) standard :=
    (F.pair_integrable 2).add (F.pair_integrable (m+2))
  have h := integral_positive (hi.sub hj) (fun x => sub_pos.mpr
    (complementary_gap m (F.pos x) (F.pos (-x)) (by rw [F.symm]; ring)))
  change 0 < ∫ x, (1+F.pair (m+4) x-(F.pair 2 x+F.pair (m+2) x)) ∂standard at h
  rw [integral_sub hi hj,integral_add (integrable_const _) (F.pair_integrable (m+4)),
    integral_add (F.pair_integrable 2) (F.pair_integrable (m+2)),integral_const,probReal_univ,
    one_smul,F.pair_integral,F.pair_integral,F.pair_integral] at h
  linarith only [h]

/-- The regular product is strictly below the clustered deletion product. -/
theorem strict_product (m : ℕ) : F.moment (m+3)^(m+4) <
    F.moment (m+4)^(m+2) * (1/4+F.moment (m+4)/2)^2 := by
  refine (F.product_interpolation m).trans_lt (mul_lt_mul_of_pos_left ?_
    (pow_pos (F.moment_pos _) _))
  have h := F.pair_gap m
  have hp := add_pos (F.moment_pos 2) (F.moment_pos (m+2))
  nlinarith only [sq_nonneg (F.moment 2 - F.moment (m+2)),
    mul_pos (sub_pos.mpr h) (add_pos hp (hp.trans h))]

end SymmetricFactor
end PachSelection.Spherical
