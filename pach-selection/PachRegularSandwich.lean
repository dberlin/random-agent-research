module

public import PachRegularMoment

@[expose] public section
noncomputable section
namespace PachSelection
open Real ApexSlope.Bary

/-- The common upper expression `Uₖ` from Theorem 7. -/
def vertexUpper (k : ℕ) := √((k:ℝ)+1) / ((k.factorial:ℝ)*ballKappa k) *
    ((k:ℝ)/(k+1))^((k:ℝ)/2)

lemma regular_angle_bounds {k : ℕ} (hk : 0 < k) :
    √((k:ℝ)+1) / ((k.factorial:ℝ)*ballKappa k) * (1+2/((k:ℝ)+1))^(-(k:ℝ)/2) ≤
      regularSolidAngle k ∧ regularSolidAngle k ≤ vertexUpper k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hb := ballKappa_pos hk
  have h := vertexDen_bounds m (a := -((m:ℝ)+1)/2) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have he : (1+1/((m:ℝ)+1))^(-((m:ℝ)+1)/2) = (((m:ℝ)+1)/(m+2))^(((m:ℝ)+1)/2) := by
    rw [neg_div,rpow_neg (by positivity),← inv_rpow (by positivity),
      show (1+1/((m:ℝ)+1))⁻¹ = ((m:ℝ)+1)/(m+2) by field_simp; ring]
  rw [he] at h
  rw [regularSolidAngle_expectation,vertexUpper,Nat.cast_succ,show (m:ℝ)+1+1 = m+2 by ring]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

lemma vertexRatio_lt {x : ℝ} (hx : 1 ≤ x) :
    (1+(x-1)/(x+1)^2)^(x/2) < √(exp 1) := by
  have hp : 0 < x := by linarith
  have hu : 0 ≤ x-1 := by linarith
  have h : 0 < 1+(x-1)/(x+1)^2 := by positivity
  rw [rpow_def_of_pos h, ← exp_half,exp_lt_exp]
  have h₁ : (x-1)/(x+1)^2 * x < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  linarith only [h₁,mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos h) hp.le]

/-- The sharper finite-dimensional form of the comparison, before taking
its uniform bound by `√e`. -/
theorem vertexUpper_ratio {k : ℕ} (hk : 0 < k) :
    vertexUpper k ≤ (1+((k:ℝ)-1)/((k:ℝ)+1)^2)^((k:ℝ)/2) * regularSolidAngle k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hx : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : 1+((k:ℝ)-1)/((k:ℝ)+1)^2 = (k/(k+1))*(1+2/((k:ℝ)+1)) := by field_simp; ring
  rw [he,mul_rpow (by positivity) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (regular_angle_bounds hk).1 (by positivity))
  unfold vertexUpper
  rw [neg_div,rpow_neg (by positivity)]
  have hz : 0 < (1+2/((k:ℝ)+1))^((k:ℝ)/2) := by positivity
  exact le_of_eq (by field_simp)

/-- Theorem 7, selection and regular-angle comparison. This is unconditional;
no section, log-concavity or external geometric inequality is required. -/
theorem selection_regular_sandwich {k : ℕ} (hk : 0 < k) :
    max (selectionConstant k) (regularSolidAngle k) ≤ vertexUpper k ∧
      vertexUpper k < √(exp 1) * regularSolidAngle k := by
  refine ⟨max_le (selectionConstant_upper hk) (regular_angle_bounds hk).2,?_⟩
  exact (vertexUpper_ratio hk).trans_lt (mul_lt_mul_of_pos_right
    (vertexRatio_lt (by exact_mod_cast hk)) (regularSolidAngle_pos hk))

/-- Theorem 7 with the geometric mean over all vertices of an arbitrary
nondegenerate simplex, in normalized unit-ball volumes. -/
theorem theorem7 {k : ℕ} (hk : 0 < k) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (hx : (ballAugment x).det ≠ 0) :
    max (selectionConstant k) ((∏ i, ballConeVolume x i 0 / ballKappa k) ^ (↑(k+1 : ℕ) : ℝ)⁻¹)
      ≤ vertexUpper k ∧ vertexUpper k < √(exp 1) * regularSolidAngle k :=
  ⟨max_le (selectionConstant_upper hk) (ballConeVolume_geom_mean_le hk x 0 hx),
    (selection_regular_sandwich hk).2⟩

end PachSelection
