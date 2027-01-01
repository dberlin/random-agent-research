module

public import SecantShape

@[expose] public section
open Set MeasureTheory Real

namespace GaussianOrthoplex.Secant
noncomputable section

variable {t s : ℝ} {H : ℝ → ℝ}

def density (H : ℝ → ℝ) (x : ℝ) := tiltWeight 0 x * H x

def raw (t : ℝ) (f : ℝ → ℝ) := ∫ x in Iic t, f x

def moment (t : ℝ) (f : ℝ → ℝ) := ∫ x in Iic t, x * (x + t) * f x

private theorem Hyp.integrable_mul (h : Hyp t H) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f x * exp (-(1 / 4 : ℝ) * x ^ 2))) :
    Integrable (fun x => f x * density H x) := by
  obtain ⟨c, hc⟩ := h.envelope
  refine (hi.const_mul (exp (log (H 0) + c ^ 2))).mono
    (hf.mul ((continuous_tiltWeight 0).measurable.mul h.meas)).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hb : density H x ≤ exp (log (H 0) + c ^ 2) * exp (-(1 / 4 : ℝ) * x ^ 2) := by
    apply le_trans (mul_le_mul_of_nonneg_left (hc x) (tiltWeight_pos 0 x).le)
    rw [tiltWeight, ← exp_add, ← exp_add, exp_le_exp]
    nlinarith only [sq_nonneg (x / 2 - c)]
  rw [mul_left_comm (exp _) (f x), norm_mul, norm_mul (f x), norm_mul (exp _)]
  simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _),
    abs_of_nonneg (show 0 ≤ density H x from mul_nonneg (tiltWeight_pos 0 x).le (h.nn x))]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem Hyp.integrable (h : Hyp t H) : Integrable (density H) := by
  have hbase := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  simpa only [one_mul] using h.integrable_mul (f := fun _ => 1) measurable_const
    (by simpa only [one_mul] using hbase)

theorem Hyp.integrable_moment (h : Hyp t H) : Integrable (fun x => x * (x + t) * density H x) := by
  apply h.integrable_mul (by fun_prop)
  have hp : (0 : ℝ) < 1 / 4 := by norm_num
  have hi := integrable_rpow_mul_exp_neg_mul_sq hp (by norm_num : (-1 : ℝ) < 2)
  simp only [rpow_two] at hi
  apply (hi.add ((integrable_mul_exp_neg_mul_sq hp).const_mul t)).congr
  exact ae_of_all _ fun x => by simp only [Pi.add_apply]; ring

theorem test_mul (H : ℝ → ℝ) (t s : ℝ) (f : ℝ → ℝ) :
    (fun x => f x * testDensity t H s x) =
      (Icc (-t - s) t).indicator (fun x => f x * intervalWeight t (tiltSec t H s) x) := by
  funext x
  exact (indicator_mul_right _ f _).symm

theorem test_integrable (H : ℝ → ℝ) (t s : ℝ) : Integrable (testDensity t H s) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    ((continuous_intervalWeight _ _).integrableOn_Icc)

theorem test_integrable_moment (H : ℝ → ℝ) (t s : ℝ) :
    Integrable (fun x => x * (x + t) * testDensity t H s x) := by
  rw [test_mul H t s (fun x => x * (x + t))]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (((show Continuous (fun x : ℝ => x * (x + t)) by fun_prop).mul
      (continuous_intervalWeight _ _)).integrableOn_Icc)

theorem test_integral {b : ℝ} (hb : b ≤ t) (f : ℝ → ℝ) :
    raw t ((Icc b t).indicator f) = ∫ x in b..t, f x := by
  rw [raw, setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right
    (show Icc b t ⊆ Iic t from fun _ hx => hx.2), integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hb]

theorem test_mass (H : ℝ → ℝ) (hst : -t - s ≤ t) :
    raw t (testDensity t H s) / tiltIntegral t 0 (fun _ => 1) =
      intervalA t (-t - s) (tiltSec t H s) := by
  rw [testDensity, test_integral hst, intervalA]

theorem Hyp.mass_match (h : Hyp t H) :
    ∃ s ∈ Icc (-t / 2) (t / 2), raw t (testDensity t H s) = raw t (density H) ∨
      s = t / 2 ∧ raw t (testDensity t H s) < raw t (density H) := by
  have ht := h.threshold
  have hl : -t / 2 ≤ t / 2 := by linarith
  have hstart : raw t (testDensity t H (-t / 2)) ≤ raw t (density H) := by
    refine integral_mono_ae (test_integrable _ _ _).restrict h.integrable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx using h.initial hx
  rcases lt_or_ge (raw t (testDensity t H (t / 2))) (raw t (density H)) with hend | hend
  · exact ⟨_, ⟨hl, le_rfl⟩, Or.inr ⟨rfl, hend⟩⟩
  have hcont : ContinuousOn (fun s => intervalA t (-t - s) (tiltSec t H s))
      (Icc (-t / 2) (t / 2)) :=
    (continuous_intervalA t).comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk h.continuous_tiltSec)
  have hq := tiltIntegral_one_pos 0 ht
  have hlo := div_le_div_of_nonneg_right hstart hq.le
  have hhi := div_le_div_of_nonneg_right hend hq.le
  rw [test_mass (t := t) (s := -t / 2) H (by linarith)] at hlo
  rw [test_mass (t := t) (s := t / 2) H (by linarith)] at hhi
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hl hcont ⟨hlo, hhi⟩
  refine ⟨s, hs, Or.inl ?_⟩
  apply (div_left_inj₀ hq.ne').mp
  rw [test_mass (t := t) (s := s) H (by linarith [hs.1])]
  exact he

end
end GaussianOrthoplex.Secant
