module

public import ApexUpperAngle

@[expose] public section
noncomputable section
namespace PachSelection.ApexSlope.Bary
open Finset MeasureTheory Real
variable {m : ℕ}

/-- Squared radial denominator of the regular vertex cone. -/
def vertexDen (u : Chart m) := 1 + ∑ i, (coeff u i)^2

lemma vertexDen_min (u : Chart m) : 1 + 1 / ((m:ℝ)+1) ≤ vertexDen u := by
  have h := sq_nonneg ‖point u‖
  rw [norm_sq] at h
  rw [le_div_iff₀ (by positivity),zero_mul] at h
  unfold vertexDen
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma coeff_sq_integrable (i : Fin (m+1)) :
    Integrable (fun u : Chart m => (coeff u i)^2) (uniform m) := by
  apply (integrable_const (1:ℝ)).mono' ((coeff_cont i).pow 2).aestronglyMeasurable
  filter_upwards [uniform_ae m] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (coeff_mem hu i).1 (coeff_mem hu i).2

lemma vertexDen_integrable (m : ℕ) : Integrable vertexDen (uniform m) :=
  (integrable_const (1:ℝ)).add (integrable_finsetSum _ (fun i _ => coeff_sq_integrable i))

/-- Sum of the barycentric second moments, using the previously established
cap law. This includes the one-dimensional simplex endpoint. -/
theorem vertexDen_mean (m : ℕ) :
    (∫ u, vertexDen u ∂uniform m) = 1 + 2/((m:ℝ)+2) := by
  by_cases h : m = 0
  · subst m
    have he (u : Chart 0) : vertexDen u = 2 := by
      norm_num [vertexDen,Fin.sum_univ_succ,coeff]
    simp_rw [he]
    rw [integral_const,probReal_univ,one_smul]
    norm_num
  have hi := @coeff_sq_integrable m
  have he (i : Fin (m+1)) : (∫ u, (coeff u i)^2 ∂uniform m) =
      2 / (((m:ℝ)+1)*(m+2)) := by
    have hcap := cap_second (by omega : 2 ≤ m+1) (coordinate i) (coordinate_cont i).measurable (cap i)
    rw [Nat.cast_succ,show (m:ℝ)+1+1 = m+2 by ring] at hcap
    refine (integral_congr_ae ?_).trans hcap
    filter_upwards [uniform_ae m] with u hu
    simp only [coordinate_eq hu]
  unfold vertexDen
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i)]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  field_simp

/-- Supporting line to a negative real power. -/
lemma rpow_support {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : a ≤ 0) :
    y^a * (1 + a * (x/y-1)) ≤ x^a := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  have h₁ : 1+a*(x/y-1) ≤ (x/y)^a := by
    rw [rpow_def_of_pos (div_pos hx hy)]
    linarith only [add_one_le_exp (log (x/y)*a),mul_le_mul_of_nonpos_left h ha]
  rw [div_rpow hx.le hy.le] at h₁
  exact (le_div_iff₀' (rpow_pos_of_pos hy a)).mp h₁

/-- Jensen's lower bound and the deterministic barycentric upper bound
in the expectation of Theorem 7. -/
theorem vertexDen_bounds (m : ℕ) {a : ℝ} (ha : a ≤ 0) :
    (1+2/((m:ℝ)+2))^a ≤ (∫ u, vertexDen u ^ a ∂uniform m) ∧
    (∫ u, vertexDen u ^ a ∂uniform m) ≤ (1+1/((m:ℝ)+1))^a := by
  let b := 1+2/((m:ℝ)+2)
  have hb : 0 < b := by unfold b; positivity
  have h₁ (u : Chart m) : 1 ≤ vertexDen u := le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have hp (u : Chart m) : 0 < vertexDen u := zero_lt_one.trans_le (h₁ u)
  have hc : Continuous (vertexDen (m := m)) := continuous_const.add
    (continuous_finsetSum _ fun i _ => (coeff_cont i).pow 2)
  have hi : Integrable (fun u => vertexDen u ^ a) (uniform m) := by
    apply (integrable_const (1:ℝ)).mono' (hc.rpow_const (fun u => Or.inl (hp u).ne')).aestronglyMeasurable
    apply ae_of_all
    intro u
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (hp u).le _)]
    exact rpow_le_one_of_one_le_of_nonpos (h₁ u) ha
  constructor
  · have hi' : Integrable (fun u => vertexDen u / b - 1) (uniform m) :=
      ((vertexDen_integrable m).div_const b).sub (integrable_const (1:ℝ))
    have h₀ : Integrable (fun u => 1 + a * (vertexDen u / b - 1)) (uniform m) :=
      (integrable_const (1:ℝ)).add (hi'.const_mul a)
    have h := integral_mono (h₀.const_mul (b^a)) hi (fun u => rpow_support (hp u) hb ha)
    rw [integral_const_mul,integral_add (integrable_const _) (hi'.const_mul a),integral_const_mul,
      integral_sub ((vertexDen_integrable m).div_const b) (integrable_const _),integral_div,
      vertexDen_mean,integral_const,probReal_univ,one_smul,div_self hb.ne',sub_self,mul_zero,
      add_zero,mul_one] at h
    exact h
  · have h := integral_mono hi (integrable_const ((1+1/((m:ℝ)+1))^a))
      (fun u => rpow_le_rpow_of_nonpos (by positivity) (vertexDen_min u) ha)
    rwa [integral_const,probReal_univ,one_smul] at h

end PachSelection.ApexSlope.Bary
