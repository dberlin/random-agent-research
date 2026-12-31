module

public import PachModerateScalar

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

def D₀ (m : ℝ) := √((1-2*m^2)*(1-5*m^2))

def adverseSum (m : ℝ) := 2*arcsin (m / D₀ m) + arcsin (2*m / 0.83)

lemma moderate_size {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.275) :
    m / D₀ m ≤ 1.379*m ∧ 2*m/0.83 ≤ 2.41*m := by
  constructor
  · refine (moderate_denominator hm hm').trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith) hm
  · rw [div_le_iff₀ (by norm_num)]
    linarith

lemma two_pi_upper : 2/π ≤ 0.637 := by
  rw [div_le_iff₀ pi_pos]
  linarith [pi_gt_d2]

lemma adverse_sum_pos {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.275) :
    0 < 1 - 2/π * adverseSum m := by
  obtain ⟨hz,hp⟩ := moderate_size hm hm'
  have h₁ := arcsin_le_arcsin (show m / D₀ m ≤ 0.38 by linarith)
  have h₂ := arcsin_le_arcsin (show 2*m / 0.83 ≤ 0.663 by linarith)
  have h₃ := arcsin_quintic (x := 0.38) (by norm_num) (by norm_num)
  have h₄ := arcsin_quintic (x := 0.663) (by norm_num) le_rfl
  unfold arcUpper at h₃ h₄
  rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
  unfold adverseSum
  linarith only [h₁,h₂,h₃,h₄,pi_gt_d2]

/-- Integral of the linear and quadratic improvements in the adverse sum.
The derivative estimate uses `r/(1+r) ≥ r-r²`. -/
def improvement (m u : ℝ) := 5 * (m / D₀ m) * (m*u^2/2 - m^2*u^3/3)

theorem moderate_endpoint {m : ℝ} (hm : 0.051 ≤ m) (hm' : m ≤ 0.275) :
    0.0433 < m * (1 - 2/π * (adverseSum m - improvement m 1) - 0.2*m^2) := by
  have hm₀ : 0 ≤ m := by linarith
  let z := m / D₀ m
  let p := 2*m / 0.83
  have hz : 0 ≤ z := by unfold z D₀; positivity
  have hp : 0 ≤ p := by unfold p; positivity
  obtain ⟨hz',hp'⟩ := moderate_size hm₀ hm'
  have hz₁ := arcsin_quintic hz (by unfold z; linarith)
  have hp₁ := arcsin_quintic hp (by unfold p; linarith)
  have htail := moderate_tail hm₀ hm' hz hz' hp hp'
  have hc : 0 ≤ 2 - 5*(m/2 - m^2/3) := by nlinarith
  have hhigh := mul_le_mul_of_nonneg_right (show m^2 ≤ 0.075625 by nlinarith) (pow_nonneg hm₀ 3)
  have hzm : z ≤ (1+5*m^2)*m := moderate_denominator hm₀ hm'
  let B := 4.41*m - 2.5*m^2 + 16.4*m^3 - 12.5*m^4
  have hB : 0 ≤ B := by
    unfold B
    linarith only [mul_nonneg (show 0 ≤ 4.41-2.5*m by linarith) hm₀,
      mul_nonneg (show 0 ≤ 16.4-12.5*m by linarith) (pow_nonneg hm₀ 3)]
  have hbound : adverseSum m - improvement m 1 ≤ B := by
    change 2*arcsin z + arcsin p - 5*z*(m*1^2/2 - m^2*1^3/3) ≤ _
    change p ≤ 2.41*m at hp'
    unfold B
    linarith only [hz₁,hp₁,htail,hp',hhigh,mul_le_mul_of_nonneg_left hzm hc,pow_nonneg hm₀ 3]
  have h := (mul_le_mul_of_nonneg_left hbound (by positivity : (0:ℝ) ≤ 2/π)).trans
    (mul_le_mul_of_nonneg_right two_pi_upper hB)
  refine (moderate_poly_lower hm hm').trans_le ?_
  unfold B at h
  unfold moderatePoly
  linarith only [mul_le_mul_of_nonneg_left h hm₀, sq_nonneg m, pow_nonneg hm₀ 3,
    pow_nonneg hm₀ 4, pow_nonneg hm₀ 5]

/-- Large pair: the dimensional constant `(4/5)^4` from Grünbaum is
sufficient with the triple formula, including the cutoff itself. -/
theorem large_endpoint {m p₃ p₄ : ℝ} (hm : 0.275 ≤ m)
    (hp : p₃ ≤ 1/8 - arcsin m / (4*π)) (hc : p₄ ≤ (1-(4/5)^4)*p₃) :
    0.044 < 8*π*(1/16-p₄) := by
  rw [le_sub_comm, div_le_iff₀ (by positivity)] at hp
  have h := (arcsin_cubic (x := 0.275) (by norm_num) (by norm_num)).trans (arcsin_le_arcsin hm)
  linarith only [h,hp,mul_le_mul_of_nonneg_left hc pi_pos.le,pi_lt_d4]

end PachSelection.Orthant
